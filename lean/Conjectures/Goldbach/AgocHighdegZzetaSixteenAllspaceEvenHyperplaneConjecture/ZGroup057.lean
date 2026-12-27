import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup056

-- SPDX-License-Identifier: Apache-2.0

section
-- CorrectSide
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}

def tax (M Y n m : ℕ) (f g : O → ℝ) (Z : ℝ) :=
  weight (cube K M) f * (weight (cube K Y) g * (Z*radius M Y n m))

lemma packet_error [Fintype (O ⧸ I)] (h : Moves (cube K M) U n f) (h' : Moves (cube K Y) V m g)
    (hp : Period I ρ) (hn : 0 < n) (hm : 0 < m) (hi : I ≠ 0) (hz : 0 ≤ Z)
    (hc : CalmSet φ s ρ Z) (c : AddChar G ℂ → ℂ) :
    ‖along (cube K M) (cube K Y) f g (fun x => sectionSum s c (φ x)) -
      folded U V (shape I n m f g ρ) (signal φ s c ρ)‖ ≤
      ampSum s c * tax M Y n m f g Z := by
  rw [tax,←mul_assoc, mul_comm (ampSum s c) (weight _ _),mul_assoc,←mul_assoc (ampSum s c),
    mul_comm (ampSum s c) (weight _ _),mul_assoc (weight _ g)]
  refine h.approx h' hp hn hm ?_
  intro x hx y hy a ha b hb
  rw [sectionSum,signal,mul_sum,←sum_sub_distrib,ampSum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ξ hξ => ?_)
  rw [mul_left_comm (ρ _),← mul_sub,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hv := (hc ξ hξ).variation (hp.norm hi (x*y)) ((x+a)*(y+b))
  rw [pull_eval,one_mul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (radius_bound hx hy ha hb) hz)

def listen (φ : O →+ G) (M Y : ℕ) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ)
    (f g : O → ℝ) := along (cube K M) (cube K Y) f g (fun x => sectionSum s c (φ x))

lemma listen_eq (φ : O →+ G) (M Y : ℕ) (s : Finset (AddChar G ℂ))
    (c : AddChar G ℂ → ℂ) (f g : O → ℝ) :
    listen φ M Y s c f g = ∑ ξ ∈ s, c ξ * along (cube K M) (cube K Y) f g (pull φ 1 ξ) := by
  simp only [listen,along,sectionSum,pull_eval,one_mul,mul_sum]
  rw [sum_comm (s:=s)]
  exact sum_congr rfl fun x _ => by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end Sixteen.Front.Arcs

end

section
-- RoutedSound
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}

def combine (φ : O →+ G) (U V : Finset O) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ)
    (p : AddChar G ℂ → Freq) (a : Freq → O → O → ℂ) :=
  ∑ ρ ∈ s.image p, folded U V (a ρ) (packet φ s c p ρ)

def TrueRows (n m : ℕ) (f g : O → ℝ) (B : Finset Freq) (a : Freq → O → O → ℂ) :=
  ∀ ρ ∈ B, ∃ I : Ideal O, I ≠ 0 ∧ Period I ρ ∧
    ∃ ft : Fintype (O ⧸ I), a ρ = @shape I ft n m f g ρ

theorem reproduce (h : Moves (cube K M) U n f) (h' : Moves (cube K Y) V m g)
    (hn : 0 < n) (hm : 0 < m) (hz : 0 ≤ Z)
    (hc : ∀ ξ ∈ s, Calm (pull φ 1 ξ) (p ξ) Z) (c : AddChar G ℂ → ℂ)
    {a : Freq → O → O → ℂ} (ha : TrueRows n m f g (s.image p) a) :
    ‖listen φ M Y s c f g - combine φ U V s c p a‖ ≤ ampSum s c * tax M Y n m f g Z := by
  have he : listen φ M Y s c f g = ∑ ρ ∈ s.image p, listen φ M Y (lines s p ρ) c f g := by
    simp only [listen_eq]
    exact (sum_fiberwise_of_maps_to (fun ξ hξ => mem_image_of_mem p hξ) _).symm
  rw [he,combine,←sum_sub_distrib,←amps s p c,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ρ hρ => ?_)
  obtain ⟨I,hi,hp,ft,heq⟩ := ha ρ hρ
  rw [heq]
  let _ := ft
  refine packet_error h h' hp hn hm hi hz ?_ c
  intro ξ hξ
  obtain ⟨hw,rfl⟩ := mem_filter.mp hξ
  exact hc _ hw

lemma realized (hf : ∀ ρ ∈ B, FinitePhase Q ρ) :
    TrueRows n m f g B (actual n m f g) := by
  intro ρ hρ
  have hi := (primitive (hf ρ hρ)).1
  let _ := finite_res hi
  refine ⟨_,hi,period_modulus ρ,Fintype.ofFinite _,?_⟩
  funext u v
  rw [actual,dite_eq_left hi]

end
end Sixteen.Front.Arcs

end

section
-- ArcBill
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}

structure FitGrid (φ : O →+ G) (U V : Finset O) (N : ℕ) (E : ℝ) : Prop where
  tol : 0 < E
  pos : 0 < N
  size : (Fintype.card G:ℝ) ≤ (1+E)*V.card*(N:ℝ)^8
  pack : ∀ u ∈ U, Packed φ V N u

lemma lower_volume (h : FitGrid φ U V N E)
    (hc : ∀ ξ ∈ s, Calm (pull φ 1 ξ) (p ξ) Z) (hr : ∀ ρ ∈ s.image p, ∀ x, ‖ρ x‖=1)
    (hz : 0 ≤ Z) (c : AddChar G ℂ → ℂ)
    {a : Freq → O → O → ℂ} (ha : ∀ u v, ∑ ρ ∈ s.image p, ‖a ρ u v‖^2 ≤ ε)
    (he : 0 ≤ ε) (hW : 0 ≤ W) (hw : ε * budget E Z N s c ≤ W^2) :
    ‖combine φ U V s c p a‖ ≤ U.card * (V.card * W) := by
  rw [combine]
  simp only [folded]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul _ _)
  intro u hu
  exact spend (fun v _ => ha u v) (packet_total (h.pack u hu) hc hr hz h.tol h.pos h.size c)
    he hW hw

lemma record (h : Moves (cube K M) U n f) (h' : Moves (cube K Y) V m g)
    (hn : 0 < n) (hm : 0 < m) (hz : 0 ≤ Z)
    (hc : ∀ ξ ∈ s, Calm (pull φ 1 ξ) (p ξ) Z) (c : AddChar G ℂ → ℂ)
    (hgrid : FitGrid φ U V N E) (hf : ∀ ρ ∈ s.image p, FinitePhase Q ρ)
    (ha : ∀ u v, ∑ ρ ∈ s.image p, ‖actual n m f g ρ u v‖^2 ≤ ε)
    (he : 0 ≤ ε) (hW : 0 ≤ W) (hw : ε * budget E Z N s c ≤ W^2) :
    ‖listen φ M Y s c f g‖ ≤
      ampSum s c * tax M Y n m f g Z + U.card * (V.card * W) := by
  have h₁ := reproduce h h' hn hm hz hc c (realized hf)
  have h₂ := lower_volume hgrid hc (fun ρ hρ => (hf ρ hρ).norm) hz c ha he hW hw
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)

end
end Sixteen.Front.Arcs

end

section
-- Outlying
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Arcs
noncomputable section

open NumberField Slice
variable {Q X M Y H n : ℕ} {t r : Fr K} {P R Z ε : ℝ}
  {ξ ρ : Freq} {x y : O} {a b : O → ℂ}
variable {I J : Ideal O}
open Seven (fiberFourier fiber_fourier_parseval)
open Brun
variable {U V S T : Finset O} {L R₀ δ F E W t₀ : ℝ} {f g : O → ℝ}
variable {m i N : ℕ} {u v : O} {B : Finset Freq}
open Patch
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {μ : Batch} {τ : ℝ}
variable {c : AddChar G ℂ → ℂ} {p : AddChar G ℂ → Freq}
variable {k : ℕ}

lemma amp_nonneg (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) : 0 ≤ ampSum s c := by
  unfold ampSum; positivity

lemma Region.off (h : Region X M Y Q Z P) (ho : ∀ ξ ∈ s, ¬ arc X Q (pull φ 1 ξ))
    (hf : ∀ x ∈ cube K M, |f x| ≤ Z) (hg : ∀ x ∈ cube K Y, |g x| ≤ Z)
    (c : AddChar G ℂ → ℂ) :
    ‖listen φ M Y s c f g‖ ≤ ampSum s c * (((M:ℝ)*Y)^8 / Z) := by
  rw [listen_eq,ampSum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ξ hξ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact h.outside (a:=fun x => f x) (b:=fun x => g x) (pull_unit _ _ _)
    (by simpa using hf) (by simpa using hg) (ho ξ hξ)

theorem variable_arc (h : Moves (cube K M) U n f) (h' : Moves (cube K Y) V m g)
    (hn : 0 < n) (hm : 0 < m) (hz : 0 ≤ Z)
    (hc : ∀ ξ ∈ s, Calm (pull φ 1 ξ) (p ξ) Z) (c : AddChar G ℂ → ℂ)
    (hgrid : FitGrid φ U V N E) (hf : ∀ ξ ∈ s, FinitePhase Q (p ξ))
    (hs : SparseRationals μ φ z τ R H) (hh : Closeout k (stamp R z) ε)
    (hl : ∀ ξ ∈ s, k ≤ grade (p ξ)) (hu : ∀ ξ ∈ s, 999/1000 ≤ μ.intensity φ z ξ)
    (hH : Z*H ≤ 1/4) (hq : 1 ≤ Q) (hq' : Q ≤ exp (3*τ))
    (ha : Controlled n f δ t₀) (hb : Controlled m g δ L) (hd : δ ≤ 1/100)
    (ht : Q ≤ exp (δ*t₀)) (ht' : Q ≤ exp (δ*L)) (he : 0 ≤ ε) (hW : 0 ≤ W)
    (hw : ε * budget E Z N s c ≤ W^2) :
    ‖listen φ M Y s c f g‖ ≤
      ampSum s c * tax M Y n m f g Z + U.card * (V.card * W) := by
  have hm' (ρ) (hρ : ρ ∈ s.image p) :
      k ≤ grade ρ ∧ Seen μ φ z H ρ ∧ FinitePhase Q ρ := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hρ
    exact ⟨hl _ hx,⟨x,hu _ hx,(hc _ hx).localize (hf _ hx).norm hz hH⟩,hf _ hx⟩
  exact record h h' hn hm hz hc c hgrid (fun _ hρ => (hm' _ hρ).2.2)
    (fade_cost hh hs hq hq' hm' ha hb hd ht ht') he hW hw

end
end Sixteen.Front.Arcs

end

section
-- SignWitness
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sign
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty α] [Nonempty β] [Nonempty γ] {A B : α → ℝ} {F : α → α → ℝ}

def cost (a b h : ℝ) := 1001/1000 + h^2 + 2*h*a*b

lemma floor_cost {a b : ℝ} (ha : |a| ≤ 10001/10000) (hb : |b| ≤ 10001/10000) (h : ℝ) :
    (h+a*b)^2 ≤ cost a b h := by
  have ht : |a*b| ≤ 10001/10000*(10001/10000:ℝ) := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hu
  unfold cost
  linarith only [hu]

lemma cross {a b d e : ℝ} (ha : |a| ≤ 10001/10000) (hb : |b| ≤ 10001/10000)
    (hd : |d| ≤ 10001/10000) (he : |e| ≤ 10001/10000) (h : ℝ) :
    1 ≤ 2*cost a b h + cost d e h + a*b*(d*e) + ((a*b)^2-(d*e)^2)/2 := by
  have h₁ := floor_cost ha hb h
  have h₂ := floor_cost hd he h
  unfold cost at *
  linarith only [h₁,h₂,sq_nonneg (2*h+a*b+d*e),sq_nonneg (h+a*b)]

end
end Sixteen.Front.Sign

end

section
-- Streak
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sign
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty α] [Nonempty β] [Nonempty γ] {A B : α → ℝ} {F : α → α → ℝ}

lemma rectangle (hA : ∀ u, |A u| ≤ 10001/10000)
    (hB : ∀ u, |B u| ≤ 10001/10000) (hF : ∀ u v, F u v = F v u) :
    1 ≤ 3*(𝔼 u, 𝔼 v, cost (A u) (B v) (F u v)) + (𝔼 u, A u*B u)^2 := by
  let C := fun u v => cost (A u) (B v) (F u v)
  have hw (u v) : 1 ≤ 3/2*(C u v + C v u) + A u*B u*(A v*B v) := by
    have h := cross (hA u) (hB v) (hA v) (hB u) (F u v)
    have ht := cross (hA v) (hB u) (hA u) (hB v) (F u v)
    unfold C
    rw [hF v u]
    linarith only [h,ht]
  have hh := expect_le_expect (s:=univ) fun u _ =>
    expect_le_expect (s:=univ) fun v _ => hw u v
  have he : (𝔼 u, 𝔼 v, C v u) = (𝔼 u, 𝔼 v, C u v) := by rw [expect_comm]
  simp only [Fintype.expect_const,expect_add_distrib,←mul_expect,←expect_mul,he] at hh
  change 1 ≤ 3*(𝔼 u, 𝔼 v, C u v) + _
  linarith only [hh]

end
end Sixteen.Front.Sign

end

section
-- DiagStreak
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sign
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty α] [Nonempty β] [Nonempty γ] {A B : α → ℝ} {F : α → α → ℝ}

lemma sq_avg (u : α → ℝ) : (𝔼 x, u x)^2 ≤ 𝔼 x, (u x)^2 := by
  let v := 𝔼 x, u x
  have h : 0 ≤ 𝔼 x, ((u x)^2 - (2*v)*u x + v^2) := by
    exact expect_nonneg fun x _ => by linarith only [sq_nonneg (u x-v)]
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,←mul_expect] at h
  unfold v at h
  linarith only [h]

lemma diagonal (hA : ∀ u, |A u| ≤ 10001/10000)
    (hB : ∀ u, |B u| ≤ 10001/10000) (hF : ∀ u v, F u v = F v u)
    (hmean : |𝔼 u, F u u| ≤ 1/10) :
    9/10 ≤ 3*(𝔼 u, 𝔼 v, cost (A u) (B v) (F u v)) +
      2*(𝔼 u, cost (A u) (B u) (F u u)) := by
  have he := (sq_avg fun u => F u u + A u*B u).trans
    (expect_le_expect fun u _ => floor_cost (hA u) (hB u) (F u u))
  rw [expect_add_distrib] at he
  have hf := pow_le_pow_left₀ (abs_nonneg _) hmean 2
  rw [sq_abs] at hf
  linarith only [he,hf,rectangle hA hB hF,
    sq_nonneg (2*(𝔼 u, F u u) + (𝔼 u, A u*B u))]

lemma cost_nonneg {a b : ℝ} (ha : |a| ≤ 10001/10000) (hb : |b| ≤ 10001/10000) (h : ℝ) :
    0 ≤ cost a b h := (sq_nonneg _).trans (floor_cost ha hb h)

end
end Sixteen.Front.Sign

end

section
-- SignTest
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sign
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty α] [Nonempty β] [Nonempty γ] {A B : α → ℝ} {F : α → α → ℝ}
variable {J : α → ℝ} {D : γ → α → ℝ} {Z : γ → α → α → ℝ}
    {P : α → ℝ} {Q : β → ℝ} {H : α → β → ℝ}

theorem force (hA : ∀ u, |A u| ≤ 10001/10000)
    (hD : ∀ b u, |D b u| ≤ 10001/10000) (hZ : ∀ b u v, Z b u v = Z b v u)
    (hme : ∀ b, |𝔼 u, Z b u u| ≤ 1/10)
    (hJ : ∀ u v, (𝔼 b, cost (A u) (D b v) (Z b u v)) ≤ 4*J u + 1/100) :
    1/25 ≤ 𝔼 u, J u := by
  let C := fun b u v => cost (A u) (D b v) (Z b u v)
  have hd : 9/10 ≤ 3*(𝔼 b, 𝔼 u, 𝔼 v, C b u v) + 2*(𝔼 b, 𝔼 u, C b u u) := by
    rw [mul_expect,mul_expect,←expect_add_distrib]
    exact le_expect univ_nonempty fun b _ => diagonal hA (hD b) (hZ b) (hme b)
  have hd₁ : (𝔼 b, 𝔼 u, C b u u) ≤ 4*(𝔼 u, J u) + 1/100 := by
    rw [expect_comm,mul_expect]
    simpa only [expect_add_distrib,Fintype.expect_const] using
      expect_le_expect (s:=univ) fun u _ => hJ u u
  have hd₂ : (𝔼 b, 𝔼 u, 𝔼 v, C b u v) ≤ 4*(𝔼 u, J u) + 1/100 := by
    rw [expect_comm,mul_expect]
    have he (u) : (𝔼 b, 𝔼 v, C b u v) ≤ 4*J u + 1/100 := by
      rw [expect_comm]
      exact expect_le univ_nonempty fun v _ => hJ u v
    simpa only [expect_add_distrib,Fintype.expect_const] using expect_le_expect (s:=univ) fun u _ => he u
  linarith only [hd,hd₁,hd₂]

end
end Sixteen.Front.Sign

end

section
-- PairSaving
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sign
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty α] [Nonempty β] [Nonempty γ] {A B : α → ℝ} {F : α → α → ℝ}
variable {J : α → ℝ} {D : γ → α → ℝ} {Z : γ → α → α → ℝ}
    {P : α → ℝ} {Q : β → ℝ} {H : α → β → ℝ}

lemma mixed (hp : ∀ u, |P u| ≤ 3) (hh : ∀ u, |𝔼 v, H u v| ≤ 1/1000) :
    -(3/1000) ≤ 𝔼 u, 𝔼 v, P u*H u v := by
  refine le_expect univ_nonempty fun u _ => ?_
  rw [←mul_expect]
  apply (abs_le.mp _).1
  rw [abs_mul]
  exact (mul_le_mul (hp u) (hh u) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma normalize (p q h : ℝ) : (1+h)^2 + 2*(p*q*(1+h)) =
    cost (p-1) (q-1) h + 2*(p*q) - 1/1000 + 2*(p*h) + 2*(q*h) := by unfold cost;ring

lemma pair_saving (hp : ∀ u, |P u| ≤ 3) (hq : ∀ v, |Q v| ≤ 3)
    (hp' : 999/1000 ≤ 𝔼 u, P u) (hq' : 999/1000 ≤ 𝔼 v, Q v)
    (hh : ∀ u, |𝔼 v, H u v| ≤ 1/1000) (hh' : ∀ v, |𝔼 u, H u v| ≤ 1/1000)
    (hc : 1/25 ≤ 𝔼 u, 𝔼 v, cost (P u-1) (Q v-1) (H u v)) :
    202/100 ≤ (𝔼 u, 𝔼 v, (1+H u v)^2) +
      2*(𝔼 u, 𝔼 v, P u*Q v*(1+H u v)) := by
  have hm : (999/1000:ℝ)*(999/1000) ≤ 𝔼 u, 𝔼 v, P u*Q v := by
    simp only [←mul_expect,←expect_mul]
    exact mul_le_mul hp' hq' (by norm_num) (by linarith)
  have hl := mixed hp hh
  have hr : -(3/1000) ≤ 𝔼 u, 𝔼 v, Q v*H u v := by
    rw [expect_comm]
    exact mixed (H:=fun v u => H u v) hq hh'
  have ht := expect_congr (s:=univ) rfl fun u _ =>
    expect_congr (s:=univ) rfl fun v _ => normalize (P u) (Q v) (H u v)
  simp only [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,←mul_expect] at ht hm hl hr
  linarith only [hm,hl,hr,ht,hc]

end
end Sixteen.Front.Sign

end

section
-- SignBridge
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sign
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty α] [Nonempty β] [Nonempty γ] {A B : α → ℝ} {F : α → α → ℝ}
variable {J : α → ℝ} {D : γ → α → ℝ} {Z : γ → α → α → ℝ}
    {P : α → ℝ} {Q : β → ℝ} {H : α → β → ℝ}

lemma shift (a b h k : ℝ) (ha : |a| ≤ 10001/10000) (hb : |b| ≤ 10001/10000)
    (hk : |h-k| ≤ 1/20) : cost a b h ≤ 2*cost a b k + 1/100 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at he
  have hf := floor_cost ha hb k
  unfold cost at *
  linarith only [he,hf,sq_nonneg (2*k-h+a*b)]

lemma move {f : β → ℝ} {g : γ → ℝ} {σ : γ → β} (hi : Function.Injective σ)
    (hc : Fintype.card β ≤ 2*Fintype.card γ) (hf : ∀ v, 0 ≤ f v)
    (he : ∀ b, g b ≤ 2*f (σ b) + 1/100) : (𝔼 b, g b) ≤ 4*(𝔼 v, f v) + 1/100 := by
  have hh : (𝔼 b, f (σ b)) ≤ 2*(𝔼 v, f v) := by
    have h₀ : ∑ b, f (σ b) ≤ ∑ v, f v := by
      rw [←sum_image (f:=f) hi.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hf v
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
      ←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (Fintype.card β:ℝ) ≤ 2*Fintype.card γ := by exact_mod_cast hc
    linarith only [mul_le_mul_of_nonneg_left hh (sum_nonneg (s:=univ) fun b _ => hf (σ b)),
      mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) (Fintype.card γ))]
  have ht := expect_le_expect (s:=univ) fun b _ => he b
  rw [expect_add_distrib,Fintype.expect_const,←mul_expect] at ht
  linarith only [ht,hh]

end
end Sixteen.Front.Sign

end

section
-- StrictPair
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sign
noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty α] [Nonempty β] [Nonempty γ] {A B : α → ℝ} {F : α → α → ℝ}
variable {J : α → ℝ} {D : γ → α → ℝ} {Z : γ → α → α → ℝ}
    {P : α → ℝ} {Q : β → ℝ} {H : α → β → ℝ}

structure PrimeInput (P : α → ℝ) : Prop where
  lo : ∀ u, 0 ≤ P u
  hi : ∀ u, P u ≤ 2+1/10000
  mean : 999/1000 ≤ 𝔼 u, P u

lemma PrimeInput.centered (hp : PrimeInput P) (u : α) : |P u - 1| ≤ 10001/10000 := by
  rw [abs_le]
  constructor <;> linarith only [hp.lo u,hp.hi u]

lemma PrimeInput.bounded (hp : PrimeInput P) (u : α) : |P u| ≤ 3 := by
  rw [abs_of_nonneg (hp.lo u)]
  linarith only [hp.hi u]

structure Symmetry (σ : α → γ → β) (Z : γ → α → α → ℝ) (H : α → β → ℝ) : Prop where
  count : Fintype.card β ≤ 2*Fintype.card γ
  inj : ∀ u, Function.Injective (σ u)
  sym : ∀ b u v, Z b u v = Z b v u
  diagonal : ∀ b, |𝔼 u, Z b u u| ≤ 1/10
  near : ∀ b u v, |Z b u v - H u (σ v b)| ≤ 1/20

theorem strict_pair {σ : α → γ → β} (hp : PrimeInput P) (hq : PrimeInput Q)
    (h : Symmetry σ Z H) (hh : ∀ u, |𝔼 v, H u v| ≤ 1/1000)
    (hh' : ∀ v, |𝔼 u, H u v| ≤ 1/1000) :
    202/100 ≤ (𝔼 u, 𝔼 v, (1+H u v)^2) +
      2*(𝔼 u, 𝔼 v, P u*Q v*(1+H u v)) := by
  refine pair_saving hp.bounded hq.bounded hp.mean hq.mean hh hh' ?_
  refine force (D:=fun b v => Q (σ v b)-1) hp.centered
    (fun b v => hq.centered _) h.sym h.diagonal ?_
  intro u w
  exact move (h.inj w) h.count
    (fun v => cost_nonneg (hp.centered _) (hq.centered _) _)
    (fun b => shift _ _ _ _ (hp.centered _) (hq.centered _) (h.near b u w))

end
end Sixteen.Front.Sign

end

section
-- SmallBox
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}

def cell (o : O) (n : ℕ) := (cubeBase n).image (o+·)

lemma cell_mem : x ∈ cell o n ↔ x-o ∈ cubeBase n := by
  rw [cell,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa using ha
  exact fun h => ⟨x-o,h,by abel⟩

lemma cell_zero (h : 0 < n) (o : O) : o ∈ cell o n := by
  rw [cell_mem,sub_self,cube_mem]
  simp [coord,h]

lemma cell_pos (h : 0 < n) (o : O) : (cell o n).Nonempty := ⟨o,cell_zero h o⟩

lemma size (o : O) (n : ℕ) : (cell o n).card = n^8 := by
  rw [cell,card_image_of_injective _ (add_right_injective o),cube_card]

lemma diameter (h : x ∈ cell o n) (h' : y ∈ cell o n) : ht (x-y) ≤ n := by
  simpa using coneCell_ht (cell_mem.mp h) (cell_mem.mp h')

lemma small (h : x ∈ cell o n) : ht (x-o) ≤ n := cube_ht (cell_mem.mp h)

lemma nat_mul (n : ℕ) (x : O) : ht ((n:O)*x) = n * ht x := by
  rw [show (n:O)*x = (n:ℤ) • x by rw [zsmul_eq_mul,Int.cast_natCast],
    ht_zsmul,Int.cast_natCast,Nat.abs_cast]

lemma nat_coord (n : ℕ) (x : O) (i : Idx K) : coord ((n:O)*x) i = (n:ℤ) * coord x i := by
  rw [show (n:O)*x = (n:ℤ) • x by rw [zsmul_eq_mul,Int.cast_natCast],coord_zsmul]

lemma grid_inj (ho : n < k) (o : O) : Set.InjOn (gridMap k) (cell o n : Set O) :=
  fun _ hx _ hy hxy => gridMap_eq_of_ht
    ((diameter hx hy).trans_lt (Nat.cast_lt.mpr ho)) hxy

end
end Sixteen.Front.Linear

end

section
-- Slope
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}

structure Slope (V : Finset O) (F : O → O) (D : ℕ) (L : ℝ) : Prop where
  pos : 0 ≤ L
  close : ∀ x ∈ V, ∀ y ∈ V, ht (F x - F y - (D:O)*(x-y)) ≤ L*ht (x-y)

lemma straight (h : geoConst K * ht (u-(D:O)) ≤ L) (V : Finset O) :
    Slope V (fun x => u*x) D L := by
  refine ⟨(mul_nonneg (geoConst_pos K).le (ht_nonneg _)).trans h,
    fun x _ y _ => ?_⟩
  rw [←mul_sub,←sub_mul]
  exact (ht_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (ht_nonneg _))

lemma curved (hL : 0 ≤ L)
    (h : ∀ x ∈ V, ∀ y ∈ V, geoConst K * ht (b*(x+y) - (D:O)) ≤ L) :
    Slope V (fun x => b*x^2) D L := by
  refine ⟨hL,fun x hx y hy => ?_⟩
  rw [show b*x^2-b*y^2-(D:O)*(x-y) = (b*(x+y)-D)*(x-y) by ring]
  exact (ht_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h x hx y hy) (ht_nonneg _))

lemma Slope.gap (h : Slope V F D L) (hx : x ∈ V) (hy : y ∈ V) :
    ((D:ℝ)-L)*ht (x-y) ≤ ht (F x-F y) := by
  have hh := ht_sub_le (F x-F y) (F x-F y-(D:O)*(x-y))
  rw [sub_sub_cancel,nat_mul] at hh
  linarith only [hh,h.close x hx y hy]

lemma Slope.inj (h : Slope V F D L) (hd : N + L < D) :
    Set.InjOn (fun p : O × O => F p.1+p.2) (↑(V ×ˢ cubeBase N)) := by
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
  obtain ⟨hx,ha⟩ := mem_product.mp hx
  obtain ⟨hy,hb⟩ := mem_product.mp hy
  change F x+a = F y+b at he
  have hxy : x = y := by
    by_contra hn
    have ha' : F x-F y = b-a := by rw [sub_eq_sub_iff_add_eq_add,he,add_comm]
    have hh := h.gap hx hy
    rw [ha'] at hh
    linarith only [hh,coneCell_ht hb ha,hd,mul_le_mul_of_nonneg_left
      (one_le_ht (sub_ne_zero.mpr hn)) (by linarith [Nat.cast_nonneg (α:=ℝ) N] : 0 ≤ D-L)]
  subst y
  exact Prod.ext rfl (add_left_cancel he)

end
end Sixteen.Front.Linear

end

section
-- SlopeBox
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}

lemma digits (hx : x ∈ cubeBase n) (hy : y ∈ cubeBase N) (hle : N ≤ D) (hm : D*n ≤ m) :
    (D:O)*x+y ∈ cubeBase m := by
  rw [cube_mem]
  intro i
  rw [coord_add,nat_coord]
  obtain ⟨h₁,h₂⟩ := (cube_mem _ _).mp hx i
  obtain ⟨h₃,h₄⟩ := (cube_mem _ _).mp hy i
  refine ⟨add_nonneg (mul_nonneg (by positivity) h₁) h₃,?_⟩
  have hv : (D:ℤ)*(coord x i+1) ≤ (m:ℤ) :=
    (mul_le_mul_of_nonneg_left (by omega : coord x i+1 ≤ (n:ℤ))
      (Int.natCast_nonneg D)).trans (by exact_mod_cast hm)
  rw [mul_add,mul_one] at hv
  omega

lemma Slope.inside (h : Slope (cell o n) F D L)
    (hle : N ≤ D) (hn : 0 < n) (hR : L*n ≤ R) (hm : D*n+2*R ≤ m)
    (hx : x ∈ cell o n) (hy : y ∈ cubeBase N) :
    F x + y ∈ cell (F o - cubeBias R) m := by
  have hd := (h.close x hx o (cell_zero hn o)).trans
    ((mul_le_mul_of_nonneg_left (small hx) h.pos).trans hR)
  have ht := (cube_overlap hd (digits (cell_mem.mp hx) hy hle
    (show D*n ≤ m-2*R by omega))).2
  rw [cell_mem]
  convert ht using 2
  abel

lemma Slope.packed (h : Slope (cell o n) (fun x => u*x) D L)
    (hd : N+L < D) (hn : 0 < n) (hR : L*n ≤ R) (hm : D*n+2*R < k) :
    Packed (gridMap k) (cell o n) N u := by
  have hle : N ≤ D := Nat.cast_le (α:=ℝ) |>.mp (by linarith [h.pos])
  intro a ha b hb he
  exact h.inj hd ha hb (grid_inj hm (u*o - cubeBias R)
    (h.inside hle hn hR le_rfl (mem_product.mp ha).1 (mem_product.mp ha).2)
    (h.inside hle hn hR le_rfl (mem_product.mp hb).1 (mem_product.mp hb).2) he)

end
end Sixteen.Front.Linear

end

section
-- MeanMove
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}
variable {H : O → ℝ} {S : Finset O} {r c e : ℝ}

lemma mean_gap (hs : S ⊆ T) (he : 0 ≤ e)
    (ht : |∑ x ∈ T, H x| ≤ e) (hr : ((T.card:ℝ)-S.card)*∑ x ∈ T, (H x)^2 ≤ e^2) :
    |∑ x ∈ S, H x| ≤ 2*e := by
  have hu : |∑ x ∈ T \ S, H x| ≤ e := by
    apply le_of_sq_le_sq _ he
    rw [sq_abs]
    have hh := sum_mul_sq_le_sq_mul_sq (T \ S) (fun _ => (1:ℝ)) H
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
    refine hh.trans ?_
    have hl := sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=T) (t:=S))
      (f:=fun x => H x ^ 2) (fun _ _ _ => sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ?_
    rwa [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  have hw := sum_sdiff hs (f:=H)
  rw [abs_le] at ht hu ⊢
  constructor <;> linarith only [ht,hu,hw]

lemma mean_pad (hn : 0 < N) (hV : V.Nonempty) (hd : Set.InjOn
    (fun p : O × O => F p.1+p.2) (↑(V ×ˢ cubeBase N)))
    (hh : ∀ x ∈ V, ∀ y ∈ cubeBase N, |H (F x)-H (F x+y)| ≤ e)
    (ht : |∑ x ∈ (V ×ˢ cubeBase N).image (fun p => F p.1 + p.2), H x| ≤
      V.card * ((N:ℝ)^8 * r)) :
    |𝔼 x ∈ V, H (F x)| ≤ e+r := by
  rw [sum_image hd,sum_product] at ht
  have hl := abs_sum_le_sum_abs (s:=V) (f:=fun x => ∑ y ∈ cubeBase N, (H (F x) - H (F x+y)))
  have hu := hl.trans <| sum_le_sum fun x hx =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => hh x hx y hy)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,cube_card,Nat.cast_pow,←mul_sum] at hu
  rw [expect_eq_sum_div_card,abs_div,abs_of_nonneg (Nat.cast_nonneg V.card : (0:ℝ) ≤ _),
    div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hV))]
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^8 by positivity)
  rw [abs_le] at ht hu
  rw [show (N:ℝ)^8 * |∑ x ∈ V, H (F x)| = |(N:ℝ)^8 * ∑ x ∈ V, H (F x)| by rw [abs_mul,abs_of_nonneg (show 0 ≤ (N:ℝ)^8 by positivity)],abs_le]
  constructor <;> linarith only [ht,hu]

end
end Sixteen.Front.Linear

end

section
-- NearAffine
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}
variable {H : O → ℝ} {S : Finset O} {r c e : ℝ}

structure Cover (V : Finset O) (F : O → O) (N : ℕ) (T : Finset O) (L : ℝ) : Prop where
  positive : 0 < N
  source : V.Nonempty
  inj : Set.InjOn (fun p : O × O => F p.1+p.2) (↑(V ×ˢ cubeBase N))
  maps : ∀ x ∈ V, ∀ y ∈ cubeBase N, F x+y ∈ T
  size : (T.card:ℝ) ≤ 2*V.card*(N:ℝ)^8
  fill : ((T.card:ℝ) - V.card*(N:ℝ)^8)*L ≤ ((T.card:ℝ)/10000)^2

lemma Cover.transfer (h : Cover V F N T L)
    (hh : ∀ x ∈ V, ∀ y ∈ cubeBase N, |H (F x)-H (F x+y)| ≤ 1/10000)
    (ht : |∑ x ∈ T, H x| ≤ T.card/10000) (hs : ∑ x ∈ T, (H x)^2 ≤ L) :
    |𝔼 x ∈ V, H (F x)| ≤ 1/1000 := by
  let S := (V ×ˢ cubeBase N).image (fun p => F p.1+p.2)
  have hsub : S ⊆ T := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact h.maps _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
  have hv : (S.card:ℝ) = V.card*(N:ℝ)^8 := by
    unfold S
    rw [card_image_of_injOn h.inj,card_product,cube_card,Nat.cast_mul,Nat.cast_pow]
  have hl : (T.card - (S.card:ℝ))*∑ x ∈ T, (H x)^2 ≤ ((T.card:ℝ)/10000)^2 := by
    refine (mul_le_mul_of_nonneg_left hs
      (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hsub)))).trans ?_
    rw [hv]; exact h.fill
  refine (mean_pad (r:=1/2500) h.positive h.source h.inj hh ?_).trans (by norm_num)
  exact (mean_gap hsub (by positivity) ht hl).trans (by linarith only [h.size])

lemma Slope.cover (h : Slope (cell o n) F D E) (hd : N+E < D)
    (hN : 0 < N) (hn : 0 < n) (hR : E*n ≤ R) (hm : D*n+2*R ≤ m)
    (hs : (m:ℝ)^8 ≤ 2*(n:ℝ)^8*(N:ℝ)^8)
    (hf : ((m:ℝ)^8-(n:ℝ)^8*(N:ℝ)^8)*L ≤ ((m:ℝ)^8/10000)^2) :
    Cover (cell o n) F N (cell (F o - cubeBias R) m) L := by
  have hle : N ≤ D := Nat.cast_le (α:=ℝ) |>.mp (by linarith [h.pos])
  refine ⟨hN,cell_pos hn _,h.inj hd,fun _ hx _ hy => h.inside hle hn hR hm hx hy,?_,?_⟩ <;>
    rw [size,size,Nat.cast_pow,Nat.cast_pow] <;> assumption

end
end Sixteen.Front.Linear

end

section
-- SymmetricProducts
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}
variable {H : O → ℝ} {S : Finset O} {r c e : ℝ}
open Sign
variable {A D₀ : Finset O} {P Q : O → ℝ}

lemma avg_subtype (U : Finset O) (f : O → ℝ) :
    (𝔼 u : U, f u) = 𝔼 u ∈ U, f u := by
  rw [Fintype.expect_eq_sum_div_card,expect_eq_sum_div_card,Fintype.card_coe]
  exact congrArg (· / (U.card:ℝ)) (sum_attach U f)

structure FitsPair (U V A : Finset O) (N : ℕ) : Prop where
  left : U.Nonempty
  right : V.Nonempty
  base : (A ×ˢ cubeBase N).Nonempty
  count : V.card ≤ 2*(A ×ˢ cubeBase N).card
  inj : ∀ u ∈ U, Set.InjOn (fun p : O × O => u*p.1+p.2) (↑(A ×ˢ cubeBase N))
  dst : ∀ u ∈ U, ∀ b ∈ A, ∀ r ∈ cubeBase N, u*b+r ∈ V

def slot (h : FitsPair U V A N) (u : U) (b : ↥(A ×ˢ cubeBase N)) : V :=
  ⟨u.val*b.val.1+b.val.2,h.dst _ u.property _ (mem_product.mp b.property).1 _
    (mem_product.mp b.property).2⟩

structure Averages (U V A : Finset O) (N : ℕ) (H : O → ℝ) : Prop where
  left : ∀ u ∈ U, |𝔼 v ∈ V, (H (u*v)-1)| ≤ 1/1000
  right : ∀ v ∈ V, |𝔼 u ∈ U, (H (u*v)-1)| ≤ 1/1000
  sq : ∀ b ∈ A, |𝔼 u ∈ U, (H (b*u^2)-1)| ≤ 1/10
  move : ∀ b ∈ A, ∀ u ∈ U, ∀ w ∈ U, ∀ r ∈ cubeBase N,
    |H (u*(w*b)) - H (u*(w*b+r))| ≤ 1/20

lemma FitsPair.symmetry (h : FitsPair U V A N) (hv : Averages U V A N H) :
    let _ := h.left.to_subtype
    let _ := h.right.to_subtype
    let _ := h.base.to_subtype
    Symmetry (slot h) (fun b u w => H (u.val*(w.val*b.val.1))-1)
      (fun u v => H (u.val*v.val)-1) := by
  let _ := h.left.to_subtype
  let _ := h.right.to_subtype
  let _ := h.base.to_subtype
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Fintype.card_coe] using h.count
  · intro u b c he
    exact Subtype.ext (h.inj _ u.property b.property c.property (congrArg Subtype.val he))
  · intro b u w
    rw [mul_left_comm u.val w.val]
  · intro b
    simpa only [avg_subtype,show ∀ t : O, t*(t*b.val.1) = b.val.1*t^2 from fun t => by ring] using
      (show |𝔼 u : U, (H (b.val.1*u.val^2)-1)| ≤ 1/10 by
        rw [avg_subtype U (fun t => H (b.val.1*t^2)-1)]
        exact hv.sq b.val.1 (mem_product.mp b.property).1)
  · intro b u v
    rw [sub_sub_sub_cancel_right]
    exact hv.move _ (mem_product.mp b.property).1 _ u.property _ v.property _
      (mem_product.mp b.property).2

end
end Sixteen.Front.Linear

end

section
-- InsetCell
open Real CMGold Seven Finset NumberField Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Geometry
noncomputable section

open Linear Arcs Project
variable {S F j h m n N A B D W R X Y b u v p q : ℕ} {δ E C L Z : ℝ}
  {o x y z t : O} {J : Ideal O} {f : O → O}
  [Fintype (Γ n)]

def inset (o : O) (X W : ℕ) := cell (o + cubeBias W) X

lemma inset_mem : x ∈ inset o X W ↔ ∀ i,
    (W:ℤ) ≤ coord x i-coord o i ∧ coord x i-coord o i < W+(X:ℤ) := by
  rw [inset,cell_mem,cube_mem]
  simp only [coord_sub,coord_add,coord_cubeBias]
  exact forall_congr' fun _ => by omega

lemma inset_small (hx : x ∈ inset o X W) :
    ht (x-o) ≤ ((W+X:ℕ):ℝ) := by
  refine cube_ht ((cube_mem _ _).mpr fun i => ?_)
  rw [coord_sub]
  have hh := inset_mem.mp hx i
  omega

lemma directed (hx : x ∈ inset t X W) (hy : y ∈ cubeBase A) (ha : A ≤ p)
    (hz : ht (z - (p:O)) * (geoConst K * ht x) ≤ R)
    (hl : N+R ≤ p*W) (hh : p*(W+X)+R ≤ N+Y) :
    z*x+y ∈ inset ((p:O)*t) Y N := by
  have hE : ht ((z-(p:O))*x) ≤ R := by
    apply le_trans (ht_mul_le _ _)
    linarith only [hz]
  refine inset_mem.mpr fun i => ?_
  have hv := inset_mem.mp hx i
  have hu := (cube_mem _ _).mp hy i
  have he : |coord ((z-(p:O))*x) i| ≤ (R:ℤ) := by
    exact_mod_cast (ht_le_iff (by positivity)).mp hE i
  rw [sub_mul,coord_sub,nat_coord,abs_le] at he
  rw [coord_add,nat_coord]
  have h₁ : ((N+R:ℕ):ℤ) ≤ (p:ℤ)*(W:ℤ) := by exact_mod_cast hl
  have h₂ : (p:ℤ)*((W:ℤ)+X)+R ≤ (N:ℤ)+Y := by exact_mod_cast hh
  have h₃ := mul_le_mul_of_nonneg_left hv.1 (Int.natCast_nonneg p)
  have h₄ := mul_le_mul_of_nonneg_left
    (show coord x i-coord t i+1 ≤ (W:ℤ)+X by omega) (Int.natCast_nonneg p)
  push_cast at h₁
  rw [mul_sub] at h₃
  rw [mul_add,mul_sub,mul_one] at h₄
  rw [mul_add] at h₂ h₄
  omega

lemma direct_core (hx : x ∈ inset t X W)
    (hz : ht (z - (p:O)) * (geoConst K * ht x) ≤ R)
    (hp : 0 < p) (hl : A+R ≤ p*W) (hh : p*(W+X)+R+A ≤ Y)
    (hy : ht y ≤ A) :
    z*x-y ∈ cell ((p:O)*t) Y := by
  have hz₀ : (0:O) ∈ cubeBase p :=
    (cube_mem _ _).mpr fun i => by simp [coord,hp]
  have hw := directed (Y:=Y-2*A) (N:=A) hx hz₀ le_rfl hz hl (by omega)
  rw [add_zero] at hw
  rw [cell_mem,cube_mem]
  intro i
  have hv := inset_mem.mp hw i
  have he : |coord y i| ≤ (A:ℤ) := by exact_mod_cast (ht_le_iff (by positivity)).mp hy i
  rw [abs_le] at he
  rw [coord_sub,coord_sub]
  omega

end
end Sixteen.Front.Geometry

end

section
-- CostTwo
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Linear
noncomputable section

open NumberField Arcs
variable {x y z o a b u v : O} {D N n m k B R W : ℕ}
  {V U T : Finset O} {L E δ Z M : ℝ} {F : O → O}
variable {H : O → ℝ} {S : Finset O} {r c e : ℝ}
open Sign
variable {A D₀ : Finset O} {P Q : O → ℝ}

structure ProductInput (U : Finset O) (P : O → ℝ) : Prop where
  lo : ∀ u ∈ U, 0 ≤ P u
  hi : ∀ u ∈ U, P u ≤ 2+1/10000
  mean : 999/1000 ≤ 𝔼 u ∈ U, P u

lemma ProductInput.sub (h : ProductInput U P) : PrimeInput (fun x : U => P x.val) :=
  ⟨fun x => h.lo _ x.property, fun x => h.hi _ x.property,by rw [avg_subtype];exact h.mean⟩

lemma avg_prod (U V : Finset O) (f : O → O → ℝ) :
    (𝔼 u : U, 𝔼 v : V, f u v) = 𝔼 u ∈ U, 𝔼 v ∈ V, f u v := by
  simp_rw [avg_subtype V]
  exact avg_subtype U (fun u => 𝔼 v ∈ V, f u v)

theorem sharp (h : FitsPair U V A N) (hv : Averages U V A N H)
    (hp : ProductInput U P) (hq : ProductInput V Q) :
    202/100 ≤ (𝔼 u ∈ U, 𝔼 v ∈ V, H (u*v)^2) +
      2*(𝔼 u ∈ U, 𝔼 v ∈ V, P u*Q v*H (u*v)) := by
  let _ := h.left.to_subtype
  let _ := h.right.to_subtype
  let _ := h.base.to_subtype
  have hd (u : U) : |𝔼 v : V, (H (u.val*v.val)-1)| ≤ 1/1000 := by
    rw [avg_subtype V (fun t => H (u.val*t)-1)]
    exact hv.left _ u.property
  have hd' (v : V) : |𝔼 u : U, (H (u.val*v.val)-1)| ≤ 1/1000 := by
    rw [avg_subtype U (fun t => H (t*v.val)-1)]
    exact hv.right _ v.property
  have hg := strict_pair hp.sub hq.sub (h.symmetry hv) hd hd'
  rw [←avg_prod U V (fun u v => H (u*v)^2),←avg_prod U V (fun u v => P u*Q v*H (u*v))]
  simpa only [add_comm (1:ℝ),sub_add_cancel] using hg

end
end Sixteen.Front.Linear

end

section
-- PeriodicBand
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}

def parallel (φ : O →+ G) (J : Ideal O) (ξ η : AddChar G ℂ) :=
  ∀ y ∈ J, ξ (φ y) = η (φ y)

def stable (φ : O →+ G) (J : Ideal O) (w : G → ℝ) :=
  ∀ y ∈ J, ∀ x, w (x + φ y) = w x

def entry (w : G → ℝ) (ξ η : AddChar G ℂ) :=
  ∑ x, (w x:ℂ) * (ξ x * conj (η x))

lemma orthog (hw : stable φ J w) (he : ¬parallel φ J ξ η) : entry w ξ η = 0 := by
  unfold parallel at he
  push Not at he
  obtain ⟨y,hy,hn⟩ := he
  have hh : entry w ξ η * (ξ (φ y)*conj (η (φ y))) = entry w ξ η * 1 := by
    rw [mul_one,entry,sum_mul]
    conv_rhs => rw [←Equiv.sum_comp (Equiv.addRight (φ y))]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight,hw y hy,AddChar.map_add_eq_mul,map_mul]
    ring
  have h₁ : ξ (φ y)*conj (η (φ y)) ≠ 1 := by
    rw [←Complex.inv_eq_conj (AddChar.norm_apply η _),←div_eq_mul_inv]
    exact fun h => hn ((div_eq_one_iff_eq (norm_ne_zero_iff.mp (by rw [AddChar.norm_apply];norm_num))).mp h)
  exact (mul_eq_mul_left_iff.mp hh).resolve_left h₁

def energy (w : G → ℝ) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) :=
  ∑ x, w x * ‖sectionSum s c x‖^2

lemma energy_eq (w : G → ℝ) (s : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) :
    (energy w s c:ℂ) = ∑ ξ ∈ s, ∑ η ∈ s, c ξ * conj (c η) * entry w ξ η := by
  simp only [energy,Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,
    ←Complex.mul_conj,sectionSum,map_sum,map_mul,sum_mul,mul_sum,entry]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end Sixteen.Front.Fixed

end

section
-- BlockEnergy
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}

def Closed (φ : O →+ G) (J : Ideal O) (s : Finset (AddChar G ℂ)) :=
  ∀ ξ ∈ s, ∀ η, parallel φ J ξ η → η ∈ s

lemma energy_under (hw : stable φ J w) (hn : ∀ x, 0 ≤ w x) (hc : Closed φ J s)
    (c : AddChar G ℂ → ℂ) : energy w s c ≤ energy w univ c := by
  have he : energy w s c + energy w sᶜ c = energy w univ c := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,energy_eq,energy_eq,energy_eq,←sum_add_sum_compl s]
    congr 1
    · refine sum_congr rfl fun ξ hξ => sum_subset (subset_univ _) fun η _ hη => ?_
      rw [orthog hw (show ¬parallel φ J ξ η from fun h => hη (hc ξ hξ η h)),mul_zero]
    refine sum_congr rfl fun ξ hξ => sum_subset (subset_univ _) fun η _ hη => ?_
    have hp : ¬parallel φ J ξ η := fun h =>
      mem_compl.mp hξ (hc η (notMem_compl.mp hη) ξ (fun u hu => (h _ hu).symm))
    rw [orthog hw hp,mul_zero]
  rw [←he]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => mul_nonneg (hn x) (sq_nonneg _))

lemma energy_turn (hw : stable φ J w) (hs : ∀ ξ ∈ s, ‖d ξ‖ = 1)
    (hc : ∀ ξ ∈ s, ∀ η ∈ s, parallel φ J ξ η → d ξ = d η)
    (c : AddChar G ℂ → ℂ) : energy w s (fun ξ => c ξ * d ξ) = energy w s c := by
  apply Complex.ofReal_injective
  rw [energy_eq,energy_eq]
  refine sum_congr rfl fun ξ hξ => sum_congr rfl fun η hη => ?_
  by_cases h : parallel φ J ξ η
  · rw [hc _ hξ _ hη h,map_mul,show c ξ * d η * (conj (c η) * conj (d η)) =
      c ξ * conj (c η) * (d η * conj (d η)) by ring,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hs _ hη]
    simp
  rw [orthog hw h,mul_zero,mul_zero]

end
end Sixteen.Front.Fixed

end

section
-- ShortTones
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Fixed
noncomputable section

open NumberField Arcs
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G}
  {s t : Finset (AddChar G ℂ)} {ξ η : AddChar G ℂ}
  {c d : AddChar G ℂ → ℂ} {w : G → ℝ} {I J : Ideal O} {a b x y : O}
  {p : AddChar G ℂ → Freq} {Z E : ℝ}
variable {ρ θ σ : Freq} {Q X B H : ℕ}

def Narrow (X Q : ℕ) := ∀ ξ ρ θ, slow X Q ξ ρ → slow X Q ξ θ → ρ = θ

lemma narrow (hb : geoConst K * H ≤ B) (hH : (Q^8)^2 < H^8)
    (hx : 64*((Q:ℝ)/X)*B ≤ 1/4) : Narrow X Q := by
  intro ξ ρ θ hρ hθ
  by_contra hn
  obtain ⟨x,hxt,hh⟩ := hρ.1.gap hθ.1 hH hb hn
  have hu := hρ.2.localize hρ.1.norm (by positivity) hx x hxt
  have hv := hθ.2.localize hθ.1.norm (by positivity) hx x hxt
  rw [norm_sub_rev] at hu
  have hd := dist_triangle (ρ x) (ξ x) (θ x)
  simp only [dist_eq_norm] at hd
  linarith only [hd,hh,hu,hv]

def tune (φ : O →+ G) (X Q : ℕ) (ξ : AddChar G ℂ) := target X Q (pull φ 1 ξ)

def short (φ : O →+ G) (J : Ideal O) (X Q : ℕ) := univ.filter (fun ξ =>
  arc X Q (pull φ 1 ξ) ∧ Period J (tune φ X Q ξ))

lemma short_mem (h : ξ ∈ short φ J X Q) :
    slow X Q (pull φ 1 ξ) (tune φ X Q ξ) ∧ Period J (tune φ X Q ξ) :=
  ⟨chosen (mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩

lemma pull_period (hp : parallel φ J ξ η) : Period J (pull φ 1 η/pull φ 1 ξ) := by
  intro x y hh
  have he : (pull φ 1 η/pull φ 1 ξ : Freq) (x-y) = 1 := by
    rw [AddChar.div_apply',pull_eval,pull_eval,one_mul,hp _ hh,div_self]
    exact norm_ne_zero_iff.mp (by rw [AddChar.norm_apply];norm_num)
  calc
    _ = (pull φ 1 η/pull φ 1 ξ : Freq) (x-y+y) := by simp
    _ = _ := by rw [AddChar.map_add_eq_mul,he,one_mul]

end
end Sixteen.Front.Fixed

end
