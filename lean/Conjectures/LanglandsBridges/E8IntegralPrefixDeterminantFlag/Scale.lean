import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Reflect
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Near

noncomputable section
namespace Flag8
open EIC Matrix HahnSeries
variable {k : Type} [Field k] {r s : ℤ} {M N : Block (F k)}

def Scale (M : Block (F k)) (r : ℤ) := ∃ z : k, z ≠ 0 ∧ M.det = single r z

theorem Scale.mul (h : Scale M r) (g : Scale N s) : Scale (M*N) (r+s) := by
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨y,hy,f⟩ := g
  exact ⟨x*y,mul_ne_zero hx hy,by rw [det_mul,e,f,single_mul_single]⟩

theorem Scale.unit (h : M.det = 1) : Scale M 0 := ⟨1,one_ne_zero,h⟩

theorem Scale.diag (v : Dim → F k) (n : Dim → ℤ) (h : ∀ i, ∃ z : k, z ≠ 0 ∧ v i = single (n i) z) :
    Scale (diagonal v) (∑ i, n i) := by
  choose z hz e using h
  refine ⟨∏ i, z i,Finset.prod_ne_zero_iff.mpr (fun i _ => hz i),?_⟩
  rw [det_diagonal]
  suffices ∀ S : Finset Dim, ∏ i ∈ S, v i = single (∑ i ∈ S, n i) (∏ i ∈ S, z i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,Finset.prod_empty]; rfl
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,e,ih,single_mul_single]

namespace Lab
variable {l : Lab} {w : Dim → J} {a d : L}

theorem Layer.total_ip (h : l.Layer d w) (a : L) :
    (∑ i, ip (l.root (w i)) a) = -7 * ip d a := by
  change (∑ i, pairing a (l.root (w i))) = _
  rw [← map_sum,h.total]
  exact ip_smul_left _ _ _

theorem scale_T (hw : l.plane ν w) (d : L) :
    ∃ M : Block (F k), Scale M (21*d 3) ∧
      l.T (k:=k) (-d) * pick (K:=F k) w = pick (K:=F k) w * M := by
  let n := fun i => 3 * ip (l.root (w i)) (-d)
  have hs : (∑ i, n i) = 21*d 3 := by
    unfold n
    rw [← Finset.mul_sum,hw.layer.total_ip,ip_neg_right,ip_comm ν,ν_ip]
    ring
  refine ⟨diagonal (fun i => mono (n i)),hs ▸ Scale.diag _ n (fun i => ⟨1,one_ne_zero,rfl⟩),?_⟩
  ext j i
  rw [T,diagonal_mul,mul_diagonal]
  simp only [pick,submatrix_apply,id_eq,Matrix.one_apply,n]
  by_cases he : j = w i
  · rw [he,ite_eq_left rfl,mul_one,one_mul]
  rw [ite_eq_right he,mul_zero,zero_mul]

theorem weight_scale (h : l.Layer d w) (ha : Rt a) (had : ip a d = 1) {z : k} (hz : z ≠ 0)
    (r : ℤ) :
    Scale (diagonal fun i => weight a (l.root (w i)) (single (-r) z)) (-7*r) := by
  let n := fun i => r * ip a (l.root (w i))
  have hs : (∑ i, n i) = -7*r := by
    unfold n
    simp only [ip_comm a (l.root _)]
    rw [← Finset.mul_sum,h.total_ip,ip_comm d,had]
    ring
  rw [← hs]
  apply Scale.diag
  intro i
  unfold n weight
  rcases h.level ha had i with hi|hi
  · rw [hi,mul_neg_one,ite_eq_left rfl]
    unfold sign
    split
    · exact ⟨z,hz,by rw [mul_one]⟩
    exact ⟨-z,neg_ne_zero.mpr hz,by rw [mul_neg_one,HahnSeries.single_neg]⟩
  rw [hi,mul_zero,ite_eq_right (by decide)]
  exact ⟨1,one_ne_zero,rfl⟩

def pole (r : ℤ) (z : k) : F k := single (-r) z
def tail (r : ℤ) (z : k) : F k := single r (-z⁻¹)

theorem pole_tail {z : k} (hz : z ≠ 0) (r : ℤ) : pole r z * tail r z = -1 := by
  rw [pole,tail,single_mul_single,neg_add_cancel,mul_neg,mul_inv_cancel₀ hz,HahnSeries.single_neg]
  rfl

theorem one_flip (h : l.Layer d w) (ha : Rt a) (had : ip a d = 1) {z : k} (hz : z ≠ 0)
    (r : ℤ) : ∃ M : Block (F k), Scale M (-7*r) ∧
      l.X a (pole r z) * pick (K:=F k) w =
        l.X (-a) (tail r z) * pick (K:=F k) (l.reflectSlots a w) * M :=
  ⟨_,weight_scale h ha had hz r,reflect_matrix h ha had (pole_tail hz r)⟩

end Lab
end Flag8
