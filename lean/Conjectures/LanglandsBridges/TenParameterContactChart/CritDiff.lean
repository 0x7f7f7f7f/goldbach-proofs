import Conjectures.LanglandsBridges.TenParameterContactChart.CritDirection

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Crit

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

abbrev N := Fin 55
abbrev Mat (T : Type) := Matrix N N T

def quad {T : Type} [CommRing T] (M : Mat T) (U : N → A T) :=
  ∑ i, ∑ j, C (M i j) * U i * U j

def slope (M : Mat S) (V : N → S) (dx dy : S) (W : N → S) (cx cy : S) : S :=
  2 * (∑ i, W i * M.mulVec V i) + (cx * dx + cy * dy)

variable (h w : I → S)

private theorem dt_term (p x y : A R) (u v : ℕ) :
    dt h w (p * x ^ u * y ^ v) =
      dt h w p * aeval h x ^ u * aeval h y ^ v +
      dt h w x * (aeval h p * (u * aeval h x ^ (u-1)) * aeval h y ^ v) +
      dt h w y * (aeval h p * aeval h x ^ u * (v * aeval h y ^ (v-1))) := by
  simp only [dt_mul,dt_pow,map_mul,map_pow]
  ring

theorem dt_poly (r s : R) (q : Fin 10 → A R) (x y : A R) :
    dt h w (poly (C r) (C s) q x y) =
      (dt h w x * Dx (algebraMap R S r) (fun j => aeval h (q j)) (aeval h x) (aeval h y) +
       dt h w y * Dy (algebraMap R S s) (fun j => aeval h (q j)) (aeval h x) (aeval h y)) +
      poly 0 0 (fun j => dt h w (q j)) (aeval h x) (aeval h y) := by
  simp only [poly,Dx,Dy,dt_add,dt_sum,dt_term]
  simp only [dt_mul,dt_pow,dt_C,aeval_C,zero_mul,zero_add,Finset.sum_add_distrib,
    mul_add,Finset.mul_sum,Nat.cast_ofNat]
  ring

private theorem quad_sum (M : Mat S) (hM : M.transpose = M) (V W : N → S) :
    (∑ i, ∑ j, (M i j * W i * V j + M i j * V i * W j)) =
      2 * (∑ i, W i * M.mulVec V i) := by
  have he (i j : N) : M j i = M i j := congrArg (fun L => L i j) hM
  simp only [Finset.sum_add_distrib,two_mul,Matrix.mulVec,dotProduct,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [he i j]
  ring

theorem dt_quad (M : Mat R) (hM : M.transpose = M) (U : N → A R) :
    dt h w (quad M U) = 2 * (∑ i, dt h w (U i) *
      ((algebraMap R S).mapMatrix M).mulVec (fun j => aeval h (U j)) i) := by
  have hMs : ((algebraMap R S).mapMatrix M).transpose = (algebraMap R S).mapMatrix M := by
    change (algebraMap R S).mapMatrix M.transpose = _
    rw [hM]
  simp only [quad,dt_sum,dt_mul,dt_C,map_mul,aeval_C,zero_mul,zero_add]
  exact quad_sum _ hMs _ _

theorem dt_split {H : A R} (M : Mat R) (hM : M.transpose = M) (U : N → A R)
    (r s : R) (q : Fin 10 → A R) (x y : A R)
    (hH : H = quad M U + poly (C r) (C s) q x y) :
    dt h w H =
      slope ((algebraMap R S).mapMatrix M) (fun i => aeval h (U i))
        (Dx (algebraMap R S r) (fun j => aeval h (q j)) (aeval h x) (aeval h y))
        (Dy (algebraMap R S s) (fun j => aeval h (q j)) (aeval h x) (aeval h y))
        (fun i => dt h w (U i)) (dt h w x) (dt h w y) +
      poly 0 0 (fun j => dt h w (q j)) (aeval h x) (aeval h y) := by
  rw [hH,dt_add,dt_quad _ _ M hM,dt_poly,slope,← add_assoc]

end TC.Crit
