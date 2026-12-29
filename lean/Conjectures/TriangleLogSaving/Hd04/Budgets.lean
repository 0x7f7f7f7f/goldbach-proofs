import Conjectures.TriangleLogSaving.Hd04.Profiles
import Conjectures.TriangleLogSaving.Hd04.HB
import Conjectures.TriangleLogSaving.Hd04.FP

open Finset Real Filter
noncomputable section
namespace HD04.Cell
variable {Z H Y z R d P : ℕ} {D : Finset ℕ}

def Regular (H R : ℕ) (S : Finset (Cell Y Z z D)) : Prop :=
  Set.InjOn pt (↑S : Set (Cell Y Z z D)) ∧ ∀ x ∈ S, x.Clean H R

def Capacity (Z H : ℕ) (Q : ℝ) : Prop :=
  ∀ {Y z d P R : ℕ} {D : Finset ℕ}, Scale Y Z d P → Thin Y d D → Z ≤ z → z ≤ 2*Z →
  ∀ S : Finset (Cell Y Z z D), Regular H R S →
    ∃ B : HB.Profile → ℝ, (∀ h ∈ HB.box Y, 0 ≤ B h) ∧
      (∑ h ∈ HB.box Y, B h) ≤ Q * (Y:ℝ)^4000 / (d:ℝ)^2 ∧
      ∀ h ∈ HB.box Y, ∀ i ∈ D, ∀ j ∈ D,
        ((Grid.part (S.filter fun x => x.profile = h) row col i j).card:ℝ) ≤ B h

theorem budget (Z H : ℕ) (hZ : 4 ≤ Z) (hH : 1 ≤ H) :
    ∃ Q : ℝ, 1 ≤ Q ∧ Capacity Z H Q := by
  classical
  obtain ⟨K,hK,fk⟩ := FP.points Z H hZ hH
  obtain ⟨Q,hQ,fq⟩ := HB.budget K hK
  refine ⟨Q,hQ,?_⟩
  intro Y z d P R D s h hzl hzh S hs
  obtain ⟨B,hb,hm,hb'⟩ := fq Y d s.hy s.hlog s.dpos s.dup
  refine ⟨B,hb,hm,?_⟩
  rintro ⟨m,a,b,c,e⟩ hf i hi j hj
  let T := Grid.part (S.filter fun x => x.profile = (m,a,b,c,e)) row col i j
  have mem {x} (hx : x ∈ T) :
      ((x ∈ S ∧ x.profile = (m,a,b,c,e)) ∧ x.row = i) ∧ x.col = j := by
    simpa only [T,Grid.mem_part,mem_filter] using hx
  obtain ⟨hp,hu⟩ := divisor_size s.hy s.dup h hi hj hf
  have hmpos : 0 < m := (mem_Icc.mp (mem_product.mp hf).1).1
  have hcard : (T.image pt).card = T.card :=
    card_image_iff.mpr (fun x hx y hy eq => hs.1 (mem hx).1.1.1 (mem hy).1.1.1 eq)
  obtain ⟨h₁,_,p₁⟩ := h.shape i hi
  obtain ⟨h₂,_,p₂⟩ := h.shape j hj
  change (T.card:ℝ) ≤ B _
  rw [← hcard]
  refine le_trans (fk Y z m (i*a) (j*b) c e (T.image pt) s.hy
    (hZ.trans hzl) hzh hmpos hp hu ?_) (hb' m a b c e i j hf p₁ p₂ h₁ h₂)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨⟨hx',hx''⟩,hi'⟩,hj'⟩ := mem hx
  exact x.inside s.hy (hs.2 x hx') hx'' hi' hj'

def Ready (ε : ℝ) (d : ℕ) (q : Rect (Cell Y Z z D)) : Prop :=
  Grid.Pattern row col (ε * d) q ∧ Grid.Same profile q

set_option maxHeartbeats 800000 in
theorem many {Q a ε A : ℝ} (hcap : Capacity Z H Q)
    (s : Scale Y Z d P) (ht : Thin Y d D) (hzl : Z ≤ z) (hzh : z ≤ 2*Z)
    (hsz : (D.card:ℝ) ≤ 4*(d:ℝ)/log Y)
    (hc : ∀ t∈D, ((Grid.close D (ε*d) t).card:ℝ) ≤ (a^2/2)*(4*(d:ℝ)/log Y))
    (ha : 0 < a) (hA : 16*a*Q ≤ A/4)
    (S : Finset (Cell Y Z z D)) (hs : Regular H R S)
    (hl : A/2*(Y:ℝ)^4000 ≤ (S.card:ℝ)*(log Y)^2) :
    ∃ G : Finset (Rect (Cell Y Z z D)), (∀ q ∈ G, q.In S ∧ Ready ε d q) ∧
      Rect.Sep G ∧ A/16*(Y:ℝ)^4000 ≤ (G.card:ℝ)*(log Y)^2 := by
  obtain ⟨B,hb,hb',hw⟩ := hcap s ht hzl hzh S hs
  have ht' : 0 < log Y := zero_lt_one.trans_le s.hlog
  have hd' : 0 < (d:ℝ) := by exact_mod_cast s.dpos
  obtain ⟨G,hG,hsep,hest⟩ := Grid.collect hsz hc (by positivity) (by positivity)
    ha.le (by apply le_of_eq; ring) (fun x _ => x.rowcol)
    (fun x _ => x.profile_mem) hb hw
  refine ⟨G,hG,hsep,?_⟩
  have hweak : (S.card:ℝ) ≤
      a * (4*(d:ℝ)/log Y)^2 * (Q * (Y:ℝ)^4000 / (d:ℝ)^2) + 4*G.card :=
    hest.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb' (by positivity)) _)
  have he := mul_le_mul_of_nonneg_right hweak (sq_nonneg (log Y))
  have hx : (a * (4*(d:ℝ)/log Y)^2 * (Q * (Y:ℝ)^4000 / (d:ℝ)^2) + 4*G.card) *
      (log Y)^2 = 16*a*Q * (Y:ℝ)^4000 + 4*((G.card:ℝ)*(log Y)^2) := by
    field_simp
    ring
  rw [hx] at he
  linarith only [hl,he,mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (Y:ℝ)^4000)]

end HD04.Cell
