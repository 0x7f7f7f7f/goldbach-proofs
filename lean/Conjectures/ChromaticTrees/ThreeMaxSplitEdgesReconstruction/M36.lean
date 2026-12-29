import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M14
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M30
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M35

noncomputable section

-- === StanleyM3.GeoRows.RigidAffine ===
section
/-! If both marked columns are affine in a single rational column,
the diagonal tests kill all but the last possible charge moment.
The last one lies above the order of the new mark. -/
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem extract_factor {α : ℚ} (hl : Van u (P*C α))
    (hn : (P*C α).coeff u≠0) :
    ∃ F : T,F.coeff 0≠0 ∧ P=X^u*F := by
  rw [coeff_mul_C] at hn
  have ha := right_ne_zero_of_mul hn
  rw [mul_comm] at hl
  obtain ⟨F,hF⟩ := (hl.cancel_unit (by rw [coeff_C_zero];exact ha)).dvd
  refine ⟨F,?_,hF⟩
  have hv := left_ne_zero_of_mul hn
  rwa [hF,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hv

theorem root_power (hD : ∀ i,Van k (D i)) (ht : Tests L D w 1 1)
    (hw : k+(m-1)*u ≤ w) (hf : F.coeff 0≠0)
    (hl : ∀ i,L i=X^u*(F*C (γ i))) (hr : r+1<m) :
    ∑ i,(D i).coeff k*γ i^r=0 := by
  have hb := Nat.mul_le_mul_right u (by omega : r≤m-1)
  have hv := (ht.low r hr).down (by omega : r*u+(k+1)≤w+1)
  rw [rescale hl] at hv
  have hh := hv.unscale.at_zero (Nat.lt_succ_self _)
  rw [moments,finsetSum_coeff] at hh
  apply mul_left_cancel₀ (pow_ne_zero r hf)
  rw [mul_zero,mul_sum,← hh]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (D i),coeff_low_mul (hD i),← constantCoeff_apply ((F*C (γ i))^r),
    map_pow,map_mul,constantCoeff_apply,constantCoeff_apply,coeff_C_zero]
  ring

theorem charge_low (hD : ∀ i,Van k (D i)) (ht : Tests L D w 1 1)
    (hw : k+(m-1)*u ≤ w) (hf : F.coeff 0≠0)
    (hl : ∀ i,L i=X^u*(F*C (γ i))) (hc : W<k+(m-1)*u) (hr : r<m) :
    Van (W+1) (moments L (fun i => X^k*C ((D i).coeff k)) r) := by
  by_cases h : r+1<m
  · have he := root_power hD ht hw hf hl h
    have hs : moments L (fun i => X^k*C ((D i).coeff k)) r =
        X^k*(X^u*F)^r*C (∑ i,(D i).coeff k*γ i^r) := by
      rw [moments,map_sum,mul_sum]
      exact sum_congr rfl fun i _ => by rw [hl,map_mul,map_pow,← mul_assoc (X^u),mul_pow];ring
    rw [hs,he,map_zero,mul_zero];exact Van.zero _
  rw [show r=m-1 by omega,rescale hl]
  apply Van.down _ hc
  rw [add_comm k]
  apply Van.scale
  exact Van.sum fun i _ => (show Van k (X^k*C ((D i).coeff k)) from dvd_mul_right _ _).right _

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem affine_scaled (b : Fin m) (hf : F.coeff 0≠0) (hh : H.coeff 0≠0)
    (hl : ∀ i,offset E b i=X^u*(F*C (γ i)))
    (hz : ∀ i,Z i-Z b=X^u*(H*C (γ i))) : False := by
  let x := fun i => F*C (γ i)
  have hi : Function.Injective (value x) := by
    intro i j he
    by_contra hn
    have hx : γ i=γ j := by
      simp only [value,x,coeff_mul_C] at he
      exact mul_left_cancel₀ hf he
    have hp := congrArg₂ (·-·) (hl i) (hl j)
    rw [offset,offset,sub_sub_sub_cancel_right,hx,sub_self] at hp
    exact (q.e_order i j hn).2 (by rw [hp,coeff_zero])
  have ht := shifted_test q.regularD b
  have hw := size_lower (floorE q b) q.start (shifted_edge q.regularD q.headD b)
  have hc : W<k+e+(m-1)*u := by have := cost_upper q b hl hi;omega
  apply triangle (by have := q.size;omega) (shifted_test q.regularV b)
    (shifted_edge q.regularV q.headV b) hf hh (initial_sum q) (U:=F*Z b)
  intro r hr
  have he := (charge_low (D:=delta A A') q.start ht hw hf hl hc hr).left F
  convert he using 1
  simp only [moments,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [delta,q.newmark,delta,pow_succ,show E i-E b=X^u*(F*C (γ i)) from hl i,show Z i=X^u*(H*C (γ i))+Z b from
    sub_eq_iff_eq_add.mp (hz i)]
  ring

theorem affine (hl : ∀ i j,E i-E j=P*C (γ i-γ j))
    (hz : ∀ i j,Z i-Z j=Q*C (γ i-γ j)) : False := by
  obtain ⟨i,b,hn,he⟩ := q.achieved
  have he₁ := q.e_order i b hn
  have he₂ := q.z_order i b hn
  rw [he,hl] at he₁
  rw [he,hz] at he₂
  obtain ⟨F,hf,hP⟩ := extract_factor he₁.1 he₁.2
  obtain ⟨H,hh,hQ⟩ := extract_factor he₂.1 he₂.2
  exact affine_scaled q b (γ:=fun i => γ i-γ b) hf hh
    (fun i => by rw [offset,hl,hP,mul_assoc]) (fun i => by rw [hz,hQ,mul_assoc])

end StanleyM3.GeoRows.Rigidity
end

-- === StanleyM3.GeoRows.RigidColumn ===
section
/-! A nonzero diagonal charge places the approximation beyond the
degree of the final frame.  The common unit can then be canceled
and the approximate affine column becomes exact. -/
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem exact_column (b : Fin m)
    (hf : ∃ (U : T) (R : Fin m → T), U.coeff 0≠0 ∧
      (∀ i,(R i).natDegree<d) ∧ ∀ i,Z i=U*R i)
    (ht : ∃ t, γ t≠0) (hv : ∀ i, Van d ((Z i-Z b)-P*C (γ i))) :
    ∃ Q : T, ∀ i j,Z i-Z j=Q*C (γ i-γ j) := by
  obtain ⟨U,R,hu,hd,he⟩ := hf
  obtain ⟨t,ht⟩ := ht
  have hz (i) : (Z i-Z b)*C (γ t)=(Z t-Z b)*C (γ i) := by
    have hh := ((hv i).right (C (γ t))).sub ((hv t).right (C (γ i)))
    have hy : Van d (U*((R i-R b)*C (γ t)-(R t-R b)*C (γ i))) := by
      convert hh using 1
      rw [he,he,he];ring
    have bound (j : Fin m) (c : ℚ) : ((R j-R b)*C c).natDegree<d :=
      (natDegree_mul_C_le ..).trans_lt ((natDegree_sub_le ..).trans_lt (max_lt (hd j) (hd b)))
    have hc := sub_eq_zero.mp ((hy.cancel_unit hu).kill ((natDegree_sub_le ..).trans_lt
      (max_lt (bound _ _) (bound _ _))))
    rw [he,he,he,← mul_sub,← mul_sub,mul_assoc,mul_assoc,hc]
  refine ⟨(Z t-Z b)*C (γ t)⁻¹,fun i j => ?_⟩
  apply mul_right_cancel₀ (C_ne_zero.mpr ht)
  rw [map_sub,mul_right_comm _ (_-_),mul_assoc _ (C (γ t)⁻¹),← map_mul,inv_mul_cancel₀ ht,
    map_one,mul_one,mul_sub,← hz i,← hz j,← sub_mul,sub_sub_sub_cancel_right]

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem straight (hc : constantAt A k) (i j : Fin m) : E i-E j=Z i-Z j := by
  rw [q.marked,hc i j,sub_self,map_zero,mul_zero,add_zero]

theorem only_product (h0 : ∀ i,charge A A' k e i=0) :
    delta B B' = fun i => Z i*J i := by
  funext i
  rw [delta,q.newmark,show (A i-A' i).coeff (k+e)=0 from h0 i,map_zero,mul_zero,add_zero]

theorem charge_needed (hc : constantAt A k) : ∃ i,(A i-A' i).coeff (k+e)≠0 := by
  by_contra! h0
  obtain ⟨b,_,_⟩ := q.achieved
  apply triangle (by have := q.size;omega) (shifted_test q.regularV b)
    (shifted_edge q.regularV q.headV b)
    (F:=1) (H:=1) (U:=Z b) (by simp) (by simp) (initial_sum q)
  intro r _
  rw [only_product q h0,one_mul,one_mul]
  simp only [moments,mul_sum,← sum_sub_distrib]
  apply Van.sum
  intro i _
  rw [straight q hc,pow_succ]
  convert Van.zero (W+1) using 1
  ring

theorem all_low (hc : constantAt A k) : ∀ i j,Van (k+e) (A i-A j) := by
  by_contra hl
  obtain ⟨_,_,hh⟩ := q.earlier hc hl
  exact affine q (fun i j => (straight q hc i j).trans (hh i j)) hh

theorem track_no_charge (b : Fin m) {α : ℚ}
    (ht : ∃ t, γ t≠0)
    (hc : ∀ i,(A i).coeff k-(A b).coeff k=α*γ i)
    (hv : ∀ i, Van (u+e) ((E i-E b)-X^u*C (γ i)*F)) :
    ∀ i,charge A A' k e i=0 := by
  intro j
  by_contra hj
  have hu := q.wide
  have hk := q.base
  have hh : d≤u+e := by
    by_contra! hd
    exact hj ((q.extra j).at_zero (by omega))
  have hz (i) : Van d ((Z i-Z b)-(X^u*F-X^k*C α)*C (γ i)) := by
    convert (hv i).down hh using 1
    rw [q.marked,hc,map_mul];ring
  obtain ⟨Q,hQ⟩ := exact_column b q.commonFactor ht hz
  apply affine q (P:=Q+X^k*C α) _ hQ
  intro i t
  have he : (A i).coeff k-(A t).coeff k=α*(γ i-γ t) := by
    linear_combination hc i - hc t
  rw [q.marked,he,hQ,map_mul,add_mul,mul_assoc]

end StanleyM3.GeoRows.Rigidity
end

-- === StanleyM3.GeoRows.RigidWeights ===
section
/-! In the absence of charges, the scaled residue moments of J vanish
identically by degree. After excluding repeated residues, the nodal
products then identify the first order of J. -/
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem label_moments (hm : 0<m) (hp : 0<e) (he : e≤u)
    (hW : (m-1)*u ≤ W) (hL : ∀ i,L i=X^u*x i)
    (hz : ∀ i,Van e (Z i-U)) (hu : U.coeff 0≠0)
    (hf : F.coeff 0=1) (hx : ∀ i,Van e (x i-C (value x i)*F))
    (hJ : ∀ i,(J i).natDegree<e)
    (ht : Tests L (fun i => Z i*J i) W 1 1) (r : ℕ) (hr : r+1<m) :
    ∑ i,J i*C (value x i)^r=0 := by
  have hb := Nat.mul_le_mul_right u (show r+1≤m-1 by omega)
  rw [Nat.succ_mul] at hb
  have hv := (ht.all r).down (by omega : r*u+e≤W)
  rw [rescale hL] at hv
  have ha : Van e (moments x (fun i => Z i*J i) r-U*F^r*(∑ i,J i*C (value x i)^r)) := by
    rw [moments,mul_sum]
    apply Van.equal
    intro i _
    convert ((hz i).combine (Restore.pow_close (hx i) r)).right (J i) using 1
    rw [mul_pow];ring
  have hh := hv.unscale.sub ha
  rw [sub_sub_cancel] at hh
  have hc : (U*F^r).coeff 0≠0 := by
    rw [← constantCoeff_apply,map_mul,map_pow,constantCoeff_apply,constantCoeff_apply,hf,
      one_pow,mul_one]
    exact hu
  apply (hh.cancel_unit hc).kill
  apply lt_of_le_of_lt _ (Nat.sub_lt hp (by decide : 0<1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [← map_pow]
  exact (natDegree_mul_C_le ..).trans (Nat.le_sub_one_of_lt (hJ i))

theorem exact_order (hs : s+(m-1)*u=W) (hL : ∀ i,L i=X^u*x i)
    (hinj : Function.Injective (value x)) (hu : ∀ i,(Z i).coeff 0≠0)
    (ht : Tests L (fun i => Z i*J i) W 1 1)
    (he : edge L (fun i => Z i*J i) W 1≠0) :
    (∀ i,Van s (J i)) ∧ ∃ i,(J i).coeff s≠0 := by
  have hv (i) := (individual ht hL hinj hs.le i).cancel_unit (hu i)
  refine ⟨hv,?_⟩
  by_contra! hh
  have hl (i) : Van u (L i) := by rw [hL];exact dvd_mul_right _ _
  have hb := size_lower hl (fun i => ((hv i).step (hh i)).left (Z i)) he
  omega

theorem distinct (hm : 4≤m) (hp : 0<u) (hs : s+(m-1)*u=W)
    (hL : ∀ i,L i=X^u*x i)
    (hz : ∀ i,Z i=U+L i-Q*(X^u*C (value x i)))
    (hu : ∀ i,(Z i).coeff 0≠0)
    (hvar : ∃ i j,value x i≠value x j)
    (hJ : ∀ r,r+1<m → (∑ i,J i*C (value x i)^r)=0)
    (ht : Tests L (fun i => Z i*J i) W 1 1)
    (he : edge L (fun i => Z i*J i) W 1≠0) : Function.Injective (value x) := by
  obtain ⟨hl,hh⟩ := reduced_test (by omega) hs ht he hL
  apply repeated hm hvar hu _ hJ hl hh
  refine ⟨X^u,coeff_eq_zero_of_lt_natTrailingDegree ?_,?_⟩
  · rw [natTrailingDegree_X_pow];exact hp
  intro i j hij
  rw [hz,hz,hij,hL,hL]
  ring

end StanleyM3.GeoRows.Rigidity
end

-- === StanleyM3.GeoRows.RigidTrack ===
section
/-! Close the recurrence after recovering the mixed moments. The
highest power already carries enough order without interpolation. -/
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem mixed_moments (hm : 4≤m) (hu : 0<u)
    (hγ : Function.Injective γ) (hQ : Q.coeff 0=0)
    (hL : ∀ i, Van u (L i) ∧ (L i).coeff u=γ i)
    (hZ : ∀ i, Z i=U+L i-Q*(X^u*C (γ i))) (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hM : ∀ r, r+1<m → Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r))
    (hU : U.coeff 0≠0) (hj : ∃ i,(J i).coeff s≠0)
    (r : ℕ) (hr : r<m) :
    Van (s+(m-1)*u) (∑ i,J i*(X^u*C (γ i))*L i^r) := by
  by_cases hh : r+1<m
  · exact restore hm hu hγ hQ hL hZ hJ hα hM hU hj r hh
  rw [show r=m-1 by omega]
  apply Van.sum
  intro i _
  exact ((hJ i).right _).mul (Restore.power_term (hL i).1.term (m-1)).low

theorem mixed_contradiction (hm : 4≤m) (hu : 0<u) (hQ : Q.coeff 0=0)
    (hW : (m-1)*u ≤ W) (hL : ∀ i,L i=X^u*x i)
    (hz : ∀ i,Z i=U+L i-Q*(X^u*C (value x i))) (hU : U.coeff 0≠0)
    (hz₀ : ∀ i,(Z i).coeff 0≠0)
    (hvar : ∃ i j,value x i≠value x j)
    (hJ : ∀ r,r+1<m → (∑ i,J i*C (value x i)^r)=0)
    (ht : Tests L (fun i => Z i*J i) W 1 1)
    (he : edge L (fun i => Z i*J i) W 1≠0) : False := by
  let s := W-(m-1)*u
  have hs : s+(m-1)*u=W := Nat.sub_add_cancel hW
  have hi := distinct hm hu hs hL hz hz₀ hvar hJ ht he
  obtain ⟨hJ₀,hj⟩ := exact_order hs hL hi hz₀ ht he
  have hl (i) : Van u (L i) ∧ (L i).coeff u=value x i := by
    rw [hL]
    exact ⟨dvd_mul_right _ _,by rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self];rfl⟩
  have hv (r) (hr : r+1<m) : Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r) := by
    rw [hs];exact ht.low _ hr
  have hsum : ∑ i,J i=0 := by simpa using hJ 0 (by omega)
  apply triangle (by omega) ht he (F:=1) (H:=1) (U:=U) (by simp) (by simp) hsum
  intro r hr
  have hh := mixed_moments hm hu hi hQ hl hz hJ₀ hJ hv hU hj r hr
  rw [hs] at hh
  have hq : Van 1 (-Q) := (show Van 1 Q from (Van.bottom Q).step hQ).opp
  have hw := hq.mul hh
  rw [add_comm 1] at hw
  convert hw using 1
  simp only [one_mul,moments,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hz,pow_succ];ring

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem track_contradiction (h : Tracks A E k e u) : False := by
  obtain ⟨i,b,hn,hρ⟩ := q.achieved
  obtain ⟨α,F,_,hf,hc,hv⟩ := h b
  have hk := q.wide.trans_le q.base
  have hu := q.pos.trans_le q.low
  have h₀ : (E i-E b).coeff u≠0 := by rw [← hρ];exact (q.e_order i b hn).2
  have h0 := track_no_charge q b (γ:=fun i => (E i-E b).coeff u) ⟨i,h₀⟩ hc hv
  have ht : Tests (offset E b) (fun i => Z i*J i) W 1 1 := by
    rw [← only_product q h0];exact shifted_test q.regularV b
  have he : edge (offset E b) (fun i => Z i*J i) W 1≠0 := by
    rw [← only_product q h0];exact shifted_edge q.regularV q.headV b
  choose x hx using fun j => (floorE q b j).dvd
  have hval (j) : (E j-E b).coeff u=value x j := by
    change (offset E b j).coeff u=_
    rw [hx,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self];rfl
  have hvar : value x i≠value x b := by
    rw [← hval,← hval,sub_self,coeff_zero];exact h₀
  have hclose (j) : Van e (x j-C (value x j)*F) := by
    have hy := hv j
    rw [hval,show E j-E b=X^u*x j from hx j,mul_assoc,← mul_sub] at hy
    exact hy.unscale
  have hm := q.size
  have hw := total_bound q
  have hJ := label_moments (by omega) q.pos q.low hw hx (floorZ q b) (q.z_unit b) hf hclose
    q.proper ht
  let Q : T := X^(k-u)*C α
  have hq : Q.coeff 0=0 :=
    (show Van (k-u) Q from dvd_mul_right _ _).at_zero (by omega)
  apply mixed_contradiction hm hu hq hw hx _ (q.z_unit b) q.z_unit ⟨i,b,hvar⟩ hJ ht he
  intro j
  rw [offset,q.marked,hc,hval,map_mul]
  unfold Q
  rw [show X^(k-u)*C α*(X^u*C (value x j))=X^k*(C α*C (value x j)) by
    rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hk.le]]
  ring

end StanleyM3.GeoRows.Rigidity
end

-- === StanleyM3.GeoRows.Rigid ===
section
/-! Rigidity at the initial cut.  Variation of the first coefficient
would supply a forbidden track. A later variation before the new mark
would put both marked columns on a common affine line. -/
namespace StanleyM3.GeoRows
open Polynomial Many
variable {m k d e u w W : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ}

theorem rigid (q : Network k d e u w W A A' E B B' Z J ρ)
    (tracks : ¬constantAt A k → Tracks A E k e u) :
    (∀ i j,Van (k+e) (A i-A j)) ∧ ∃ i,(A i-A' i).coeff (k+e)≠0 := by
  have hc : constantAt A k := by_contra fun h => Rigidity.track_contradiction q (tracks h)
  exact ⟨Rigidity.all_low q hc,Rigidity.charge_needed q hc⟩

end StanleyM3.GeoRows
end

-- === StanleyM3.Many.RowOrder ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable (q : Scene k d e u A A' E B B' Z J ρ)
include q

theorem Scene.away (h : i ≠ j) (hc : c ≤ 1) (z v : T) :
    Van (c+ρ i j) (A i-A' j+X^c*z*(E i-E j)+X^(d-1+c)*v*(B i-B' j)) := by
  have hd := (q.between i j h).2
  have hs := q.base
  have hm : Van 1 (B i-B' j) := by rw [Van,pow_one];exact q.common _ _
  rw [mul_assoc (X^c),mul_assoc (X^(d-1+c))]
  exact ((q.uniform i j).down (by omega) |>.add
    (((show Van _ _ from (q.e_order _ _ h).1).left z).scale c)).add
      (((hm.left v).scale (d-1+c)).down (by omega))

theorem Scene.row_floor (hc : c ≤ 1) (z v : T)
    (hh : Van n (A i-A' i + X^(d-1+c)*v*(B i-B' i))) :
    Van (n+(c*(m-1)+localSum ρ i)) (atLine A A' E B B' i (X^c*z) (X^(d-1+c)*v)) := by
  have he : c*(m-1)+localSum ρ i = ∑ j ∈ univ.erase i,(c+ρ i j) := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,mul_comm c]; rfl
  rw [atLine,← mul_prod_erase _ _ (mem_univ i),he,sub_self,mul_zero,add_zero]
  exact hh.mul (Van.prod (k:=fun j => c+ρ i j) fun j hj =>
    q.away (mem_erase.mp hj).1.symm hc z v)


theorem Scene.first_order (hc : c ≤ 1) (hn : Van n (A i-A' i)) (w z : T) :
    Van (n+(c*(m-1)+localSum ρ i))
      ((gap (times c E) (times 0 A) (times 0 A') z 1).eval w) := by
  have := q.base
  have := q.wide
  rw [main_power _ _ _ B B']
  apply Van.left
  refine q.firstColumn i c _ (by omega) ?_ _ _
  intro t
  simpa only [mul_zero] using q.row_floor (n:=n) (i:=i) hc t 0
    (by simpa only [mul_zero,zero_mul,add_zero] using hn)

theorem Scene.second_order (hc : c ≤ 1) (hh : n ≤ e) (hn : Van n (B i-B' i)) (w z : T) :
    Van (d-1+c+n+(c*(m-1)+localSum ρ i))
      ((gap (times c E) (times (d-1+c) B) (times (d-1+c) B') z 1).eval w) := by
  have := q.base
  have := q.wide
  rw [new_power]
  apply Van.left
  apply high_marks (A:=A) (A':=A')
  refine q.secondColumn i c (d-1+c) _ (by omega) (by omega) ?_
  intro t v
  apply q.row_floor hc t v
  rw [mul_assoc]
  exact ((q.start i).down (by omega)).add ((hn.left v).scale _)


theorem Scene.d_tests (hn : Van n (A i-A' i)) :
    Tests E (delta A A') (n+localSum ρ i) 1 1 := by
  constructor
  · intro l
    exact extract_linear (q.first_order (c:=0) (by decide) hn) l (by simp)
  intro l hl
  exact extract_linear (q.first_order (c:=1) (by decide) hn) l
    (by simp only [one_mul];omega)

theorem Scene.v_tests (hh : n ≤ e) (hn : Van n (B i-B' i)) :
    Tests E (delta B B') (n+localSum ρ i) 1 1 := by
  constructor
  · intro l
    exact extract_linear (q.second_order (c:=0) (by decide) hh hn) l
      (by simp only [zero_mul];omega)
  intro l hl
  exact extract_linear (q.second_order (c:=1) (by decide) hh hn) l
    (by simp only [one_mul];omega)

theorem Scene.edge_ne {Y Y' : Fin m → T} {t : ℚ}
    (hv : Term n (Y i-Y' i) t) (ht : t≠0)
    (hp : Tests E (delta Y Y') (n+localSum ρ i) 1 1) :
    edge E (delta Y Y') (n+localSum ρ i) 1 ≠ 0 := by
  obtain ⟨_,he,he'⟩ := den_term (ρ:=ρ) (x:=E) (fun j h => (q.e_order i j h).1)
    (fun j h => (q.e_order i j h).2) hv ht
  exact ((hp.node (by decide) i).coeff.symm.trans he.coeff).trans_ne he'

theorem Scene.network : ∃ w W, Network k d e u w W A A' E B B' Z J ρ := by
  obtain ⟨i,n,t,_,hn,hv,ht⟩ := q.get_term
  obtain ⟨l,s,hd,hs⟩ := first_term (sub_ne_zero.mpr (q.unequal i))
  have hD := q.d_tests hd.low
  have hV := q.v_tests hn hv.low
  exact ⟨_,_,q,hD,hV,q.edge_ne hd hs hD,q.edge_ne hv ht hV⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Quotients ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

theorem den_sub {x D : Fin m → T} (h : i≠j) :
    den x D i-den x D j=(x i-x j)*eraseSum x D (omitTwo i j) 0 := by
  have h₁ : insert j (omitTwo i j)=univ.erase i := by
    exact insert_erase (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
  have h₂ : insert i (omitTwo i j)=univ.erase j := by
    rw [omitTwo,erase_right_comm]; exact insert_erase (mem_erase.mpr ⟨h,mem_univ _⟩)
  rw [← erase_den,← erase_den,← h₁,← h₂,
    erase_step x D _ (by simp [omitTwo]),erase_step x D _ (by simp [omitTwo])]
  ring

theorem Tests.close_den {x D : Fin m → T} (p : Tests x D f 1 1) (h : i≠j)
    (he : Van n (x i-x j)) : Van (n+(f+1)) (den x D i-den x D j) := by
  rw [den_sub h]
  exact he.mul (p.erase_low (by have := card_omit h;omega))

theorem exchange_den (x D V : Fin m → T) (i : Fin m) :
    den x D i * V i = den x V i * D i := by
  rw [den,den]
  ring


theorem exchange_add (x D V : Fin m → T) (i j : Fin m) :
    den x D i * (V i+V j) = den x V i * (D i+D j) +
      (den x D i-den x D j)*V j - (den x V i-den x V j)*D j := by
  rw [mul_add,exchange_den x D V i,mul_add,sub_mul,exchange_den x D V j]
  ring

variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {w W : ℕ}
variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem Network.transfer (i : Fin m) :
    Van (W+(k+e)) (den E (delta A A') i * (B i-B' i)) := by
  change Van _ (den E (delta A A') i * delta B B' i)
  rw [exchange_den]
  exact (q.regularV.node (by decide) i).low.mul (q.start i)

theorem Network.ratio {t : ℚ} (ht : t ≠ 0) (hn : Term n (B i-B' i) t) :
    W+(k+e) ≤ w+n :=
  ((q.regularD.node (by decide) i).mul hn).le (mul_ne_zero q.headD ht) (q.transfer i)

theorem Network.minimum (hi : (A i-A' i).coeff (k+e) ≠ 0) :
    ∃ n t, n ≤ e ∧ Term n (B i-B' i) t ∧ t ≠ 0 ∧ w+n=W+(k+e) := by
  obtain ⟨j,s,v,_,hs,hj,hv⟩ := q.get_term
  have hh := q.ratio hv hj
  have h₁ := (q.regularV.node (by decide) i).mul (q.start i).term
  have h₂ : ∀ n, Van n (B i-B' i) → w+n ≤ W+(k+e) := by
    intro l h
    apply h₁.le (mul_ne_zero q.headV hi)
    change Van _ (den E (delta B B') i * delta A A' i)
    rw [exchange_den]
    exact (q.regularD.node (by decide) i).low.mul h
  have hn : B i-B' i ≠ 0 := by
    intro h
    have hj' := h₂ (s+1) (by rw [h];exact Van.zero _)
    omega
  obtain ⟨n,t,ht,hne⟩ := first_term hn
  have hv' := (h₂ n ht.low).antisymm (q.ratio hne ht)
  exact ⟨n,t,by omega,ht,hne,hv'⟩


theorem Network.reflect_pair (h : i ≠ j)
    (hi : (A i-A' i).coeff (k+e)≠0)
    (hd : Van (ρ i j+(k+e)+1) ((A i-A' i)+(A j-A' j))) : False := by
  obtain ⟨n,t,hn,ht,ht',hr⟩ := q.minimum hi
  have he : Van (ρ i j) (E i-E j) := (q.e_order i j h).1
  have hj : Van n (B j-B' j) :=
    (q.regularD.node (by decide) j).cancel q.headD (by rw [hr]; exact q.transfer j)
  apply q.rejoin h hn ht' ht
  apply (q.regularD.node (by decide) i).cancel q.headD
  change Van _ (den E (delta A A') i * (delta B B' i+delta B B' j))
  rw [exchange_add]
  exact ((((q.regularV.node (by decide) i).low.mul hd).down (by omega)).add
    (((q.regularD.close_den h he).mul hj).down (by omega))).sub
    (((q.regularV.close_den h he).mul (q.start j)).down (by omega))

end StanleyM3.Many
end

-- === StanleyM3.Pairing.Binomial ===
section
/-! Polarization of the first layer. The scalar parameters have weight
zero, and the binomial coefficients count the orders of the commuting
directional derivatives. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {D E : Op} {c : ℕ → ℕ} {f g : RTree → R}

theorem Direction.scale_pow (hd : Direction a L c D) (ha : Low L A) (n : ℕ) (F : R) :
    ((A • D)^n) F = A^n * (D^n) F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,LinearMap.smul_apply,smul_eq_mul,hd.leibniz,
      hd.kill (ha.pow n),zero_mul,zero_add,pow_succ' A,pow_succ' D,mul_apply_eq_comp,mul_assoc]

theorem Direction.left_power (hd : Direction a L c D) (ha : Low L A) (n : ℕ) (F : R) :
    (D^n) (A*F) = A * (D^n) F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,hd.leibniz,hd.kill ha,zero_mul,zero_add,mul_apply_eq_comp]

def mixedPart (D E : Op) (n j : ℕ) (F : R) := (E^(n-j)) ((D^j) F)

def polar (D E : Op) (n i : ℕ) (F : R) (j : ℕ) :=
  (n.choose j : R) * layer (mixedPart D E n j F) i

def homogeneous (n : ℕ) (f : ℕ → R) (A B : R) :=
  ∑ j ∈ range (n+1), A^j * B^(n-j) * f j

def homPoly (n : ℕ) (f : ℕ → R) (P Q : R[X]) :=
  ∑ j ∈ range (n+1), P^j * Q^(n-j) * C (f j)

theorem homPoly_eval (n : ℕ) (f : ℕ → R) (P Q : R[X]) (z : R) :
    (homPoly n f P Q).eval z = homogeneous n f (P.eval z) (Q.eval z) := by
  simp only [homPoly,homogeneous,eval_finsetSum,eval_mul,eval_pow,eval_C]

theorem polar_eq (hd : Direction a L c D) (he : Direction a L c E)
    (ha : Low L A) (hb : Low L B) (ha' : Pure 0 A) (hb' : Pure 0 B) (F : R) (n i : ℕ) :
    layer (((A • D + B • E)^n) F) i = homogeneous n (polar D E n i F) A B := by
  rw [((hd.scale ha).commute (he.scale hb)).add_pow,LinearMap.sum_apply,layer_sum]
  apply sum_congr rfl
  intro j _
  rw [← nsmul_eq_mul',LinearMap.smul_apply,layer_smul,nsmul_eq_mul,mul_apply_eq_comp,
    he.scale_pow hb,hd.scale_pow ha,hd.left_power (hb.pow _),
    show (D^j) ((E^(n-j)) F) = mixedPart D E n j F from by
      rw [← mul_apply_eq_comp (D^j),((hd.commute he).pow_pow _ _).eq,
        mul_apply_eq_comp,mixedPart]]
  have hp := pure_pow ha' j
  have hq := pure_pow hb' (n-j)
  rw [zero_mul] at hp hq
  rw [layer_zero_mul hp,layer_zero_mul hq,polar]
  ring

theorem polar_part (a b n i : ℕ) (F : R) (j : ℕ) :
    polar (part a) (part b) n i F j =
    (n.choose j : R) * layer (mix a b j (n-j) F) i := by
  rw [polar,mixedPart,part_pow,part_pow,mix]

theorem polar_T (p : Pair a m s l h u u)
    (hd : Direction a L c D) (he : Direction a L c E)
    (hf : ∀ z ∈ l+h, D z.Q = f z) (hg : ∀ z ∈ l+h, E z.Q = g z)
    (x y : ℚ) (n i : ℕ) :
    homogeneous n (polar D E n i (bigDelta l h)) (scalar x) (scalar y) =
    (n.factorial:R) * T i n l h (fun z => scalar x * f z + scalar y * g z) := by
  rw [← polar_eq hd he (low_const _ _) (low_const _ _) (pure_scalar x) (pure_scalar y)]
  apply panel_factor p ((hd.scale (low_const _ _)).add (he.scale (low_const _ _)))
  intro z hz
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    hf z hz,hg z hz]

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.LabelPencil ===
section
/-! The pencil at a single label position. The zero-order slope is the
indicator of that position. The omitted common part can be removed
before the genuine-root comparison. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical

def bit (x : RTree) (j : ℕ) : ℚ := if Present x j then 1 else 0

theorem bit_zero (x : RTree) : bit x 0 = 1 := by simp [bit,present_zero]

theorem slope_at_zero (hx : x.order = a) (hj : 2*j < a) :
    layer (slope (a-j) x) 0 = scalar (bit x j) := by
  by_cases h : j = 0
  · rw [h,Nat.sub_zero,slope,top_deriv hx,bit_zero]
    simp [layer,scalar]
  have hp := Nat.pos_of_ne_zero h
  have he := StanleyM3.Path.indicator x hp (by omega)
  rw [hx] at he
  rw [slope_zero hx (by omega) (by omega),he]
  by_cases hs : Present x j <;> simp [bit,scalar,hs]

def baseSlope (k : ℕ) (z : ℚ) (x : RTree) := scalar z * label k x - initial x.P k

theorem base_lead (hk : k < x.order) (z : ℚ) :
    WeightAt (shifted (baseSlope k z) x) k ((1+scalar z)*label k x) := by
  have hp : Pure k (scalar z*label k x) := by
    simpa only [Nat.zero_add] using! pure_mul (pure_scalar z) (layer_pure x.P k)
  rw [shifted,baseSlope,show x.Q + (scalar z*label k x - initial x.P k) =
    x.Q - initial x.P k + scalar z*label k x by ring,add_mul,one_mul]
  exact (shifted_prefix hk).add (weight_pure hp)

namespace Gamma
variable (g : Gamma a m s k l h u)
include g

theorem basic : Stage a m s k k 0 l h u := g.stage le_rfl g.short g.upper

theorem base_support (z : ℚ) : Supports a k 0 (l+h) (baseSlope k z) :=
  (g.theta.scale (low_const k z)).minus g.basic.prefix_column

theorem base_value (z : ℚ) :
    T (m*k) (m-1) l h (baseSlope k z)+T (m*k) m l h (baseSlope k z) =
    (1+scalar z)^m * labelDelta k l h := by
  have he (t : Multiset RTree) (ht : t.card = m) (hs : ∀ y ∈ t, y ∈ l+h) :
      layer (product (shifted (baseSlope k z)) t) (m*k) =
      (1+scalar z)^m * product (label k) t := by
    have hh := weight_product (f := shifted (baseSlope k z))
      (f' := fun y => (1+scalar z)*label k y) (l := t)
      (fun y hy => base_lead (by rw [g.maximal y (hs y hy)]; have := g.short; omega) z)
    rw [ht,product_scale,ht] at hh
    exact hh.value
  rw [← g.basic.at_one (g.base_support z),StanleyM3.Path.layer_sub,
    he l g.lenL (fun _ hx => Multiset.mem_add.mpr (.inl hx)),
    he h g.lenR (fun _ hx => Multiset.mem_add.mpr (.inr hx)),labelDelta,mul_sub]

theorem base_top (z : ℚ) :
    T (m*k) m l h (baseSlope k z) = (scalar z)^m * labelDelta k l h := by
  let f := fun x => scalar z * label k x
  have hd (x : RTree) : Pure k (f x) := by
    simpa only [Nat.zero_add] using! pure_mul (pure_scalar z) (layer_pure x.P k)
  obtain ⟨x,hx⟩ := g.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hf : Supports a k 0 (l+h) f := g.theta.scale (low_const k z)
  have he (t : Multiset RTree) (ht : t.card = m) :
      layer (product (fun y => f y + -1) t) (m*k) = (scalar z)^m * product (label k) t := by
    have hp := Nat.mul_lt_mul_of_pos_right (show m-1 < m by have := g.three; omega) g.positive
    have hu (y : RTree) : (wt (f y)).natDegree ≤ k := by
      rw [hd y]; exact natDegree_C_mul_X_pow_le ..
    have hv := weight_product (f := f) (f' := f) (l := t) (fun y _ => weight_pure (hd y))
    rw [ht] at hv
    rw [product_omit (f := f) (fun y _ => hu y) ht (by have := g.three; omega) hp.le
      (by omega),hv.value,show layer (M3.sel f t (m-1)) (m*k) = 0 from
        coeff_eq_zero_of_natDegree_lt ((sel_bound (f := f) (fun y _ => hu y) _).trans_lt hp),
      sub_zero,show product f t = _ from product_scale (label k) t (scalar z),ht]
  have hb : layer (-initial x.P k) 0 = layer (-1:R) 0 := by
    have hh := initial_const x g.positive
    simp only [layer] at hh ⊢
    rw [map_neg,coeff_neg,hh,map_neg,map_one,coeff_neg,coeff_one,ite_eq_left rfl]
  rw [T_congr (f := baseSlope k z) (g := fun y => f y + -initial x.P k)
      (fun y hy => by rw [baseSlope,initial_common g hy hx',sub_eq_add_neg]),
    g.basic.eval_top hf hb,T,panel_top g.toPair,StanleyM3.Path.layer_sub,
    he l g.lenL,he h g.lenR,labelDelta,mul_sub]

theorem base_next (z : ℚ) :
    T (m*k) (m-1) l h (baseSlope k z) =
      ((1+scalar z)^m - (scalar z)^m)*labelDelta k l h := by
  rw [sub_mul,← g.base_value z,g.base_top,add_sub_cancel_right]

theorem raw_next (hx : x ∈ l+h) (z : ℚ) :
    T (m*k) (m-1) l h (fun y => scalar (-1-bit x k*z)*1 + scalar z*slope (a-k) y) =
      ((1+scalar z)^m - (scalar z)^m)*labelDelta k l h := by
  let B := slope (a-k) x-label k x
  let A := initial x.P k + scalar (-1-bit x k*z) + scalar z * B
  have hxo := g.maximal x hx
  have hk := g.short
  have hb : Low k B :=
    (low_degree ((slope_bound hxo _).trans (by omega))).sub (low_layer x.P le_rfl)
  have ha : Low k A := ((initial_low x.P (by omega : k ≤ k+1)).add
      (low_const _ _)).add ((low_const _ _).mul hb)
  have h0 : layer A 0 = 0 := by
    unfold A B
    rw [Connected.layer_add,Connected.layer_add,initial_const _ g.positive,
      layer_pure_eq (pure_scalar _),layer_zero_mul (pure_scalar _),
      StanleyM3.Path.layer_sub,slope_at_zero hxo hk,label,upper_low x g.positive]
    simp only [scalar,map_sub,map_neg,map_one,map_mul]
    ring
  rw [← g.base_next z,← g.basic.common_shift (g.base_support z) ha h0]
  apply T_congr
  intro y hy
  have he : slope (a-k) y = B + label k y := by
    unfold B
    linear_combination slope_difference g.toPair g.failure g.common hx hy
  rw [baseSlope,he,initial_common g hy hx]
  unfold A
  ring

end Gamma
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.OriginalLayer ===
section
/-! Original coordinates of the degree-(m-1) first layer. The argument
uses one univariate identity and keeps the factorial for the ordered
derivatives. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

def pairCoeff (a m k : ℕ) (l h : Multiset RTree) :=
  polar (part a) (part (a-k)) (m-1) (m*k) (bigDelta l h)

def signedTop (m k : ℕ) (l h : Multiset RTree) :=
  ((m-1).factorial:R) * labelDelta k l h

theorem Gamma.pair_poly (g : Gamma a m s k l h u) (hx : x ∈ l+h)
    (Z : R[X]) (hz : ∀ z : ℚ, ∃ t, Z.eval (scalar z) = scalar t) :
    homPoly (m-1) (pairCoeff a m k l h) (-1-C (scalar (bit x k))*Z) Z =
      ((1+Z)^m-Z^m)*C (signedTop m k l h) := by
  apply scalar_ext
  intro z
  obtain ⟨t,ht⟩ := hz z
  have hs : scalar (-1-bit x k*t) = -1-scalar (bit x k)*scalar t := by
    simp [scalar]
  rw [homPoly_eval,eval_sub,eval_neg,eval_one,eval_mul,eval_C,ht,← hs,
    eval_mul,eval_sub,eval_pow,eval_add,eval_one,eval_pow,eval_C,ht,pairCoeff,
    polar_T (f := fun _ => 1) (g := slope (a-k)) g.toPair g.basic.top
      (g.basic.free (j := k) le_rfl (.inr rfl)) (fun y hy => top_deriv (g.maximal y hy))
      (fun _ _ => rfl),g.raw_next hx,signedTop]
  ring

theorem hom_neg_coeff (f : ℕ → R) (hi : i ≤ n) :
    (homPoly n f (-1) X).coeff (n-i) = (-1)^i*f i := by
  have h (j : ℕ) : (-1:R[X])^j * X^(n-j) * C (f j) =
      C ((-1)^j * f j) * X^(n-j) := by
    rw [map_mul,map_pow,map_neg,map_one]; ring
  rw [homPoly,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega)),
    h,coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j hj hne
  have := mem_range.mp hj
  rw [h,coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem Gamma.absent_entry (g : Gamma a m s k l h u) (hx : x ∈ l+h)
    (ha : ¬ Present x k) (hi : i < m) :
    (-1)^i * pairCoeff a m k l h i = (m.choose (i+1):R) * signedTop m k l h := by
  have he := g.pair_poly hx X (fun z => ⟨z,eval_X⟩)
  rw [bit,ite_eq_right ha,scalar,map_zero,map_zero,zero_mul,sub_zero,add_comm (1:R[X])] at he
  rw [← hom_neg_coeff _ (by omega : i ≤ m-1),he,coeff_mul_C,coeff_sub,coeff_X_add_one_pow,
    coeff_X_pow,ite_eq_right (by omega),sub_zero,Nat.sub_sub,
    Nat.add_comm 1,Nat.choose_symm hi]

theorem shifted_pow_zero (n : ℕ) : ((X-1:R[X])^n).coeff 0 = (-1)^n := by
  rw [coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_X,eval_one,zero_sub]

theorem shifted_pow_one (n : ℕ) : ((X-1:R[X])^n).coeff 1 = n*(-1)^(n-1) := by
  rw [show (X-1:R[X]) = X + C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
  simp [mul_comm]

theorem shifted_hom (f : ℕ → R) (hn : 0 < n) (hi : i ≤ 1) :
    (homPoly n f (-X) (X-1)).coeff i =
      ((X-1)^n : R[X]).coeff i * f 0 - (X*(X-1)^(n-1) : R[X]).coeff i * f 1 := by
  rw [homPoly,finsetSum_coeff,
    ← add_sum_erase _ _ (show 0 ∈ range (n+1) by simp),sum_eq_single_of_mem 1 (by simp;omega)]
  · rw [pow_zero,one_mul,Nat.sub_zero,coeff_mul_C,pow_one,
      show (-X:R[X]) * (X-1)^(n-1) = -(X*(X-1)^(n-1)) by ring,
      coeff_mul_C,coeff_neg,neg_mul]
    ring
  intro j hj hne
  have hj' := (mem_erase.mp hj).1
  have hd : (X:R[X])^j ∣ (-X)^j * (X-1)^(n-j) * C (f j) := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    have h : (X:R[X]) ∣ (-X:R[X]) := ⟨-1,by ring⟩
    exact pow_dvd_pow_of_dvd h j
  exact X_pow_dvd_iff.mp hd _ (by omega)

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Entries ===
section
/-! The pure z^N term and the x z^(N-1) term. These are the only two
coefficients used for the forced earlier position. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}


theorem Gamma.present_entries (g : Gamma a m s k l h u) (hx : x ∈ l+h)
    (hp : Present x k) :
    pairCoeff a m k l h 0 = signedTop m k l h ∧
    pairCoeff a m k l h 1 = -signedTop m k l h := by
  have he := g.pair_poly hx (X-1) (fun z => ⟨z-1,by simp [scalar]⟩)
  have hm := g.three
  rw [bit,ite_eq_left hp,scalar,map_one,map_one,one_mul,
    show (-1:R[X])-(X-1) = -X by ring,show (1:R[X])+(X-1) = X by ring] at he
  have h0 := congrArg (fun q : R[X] => q.coeff 0) he
  rw [shifted_hom _ (by omega) (by omega),shifted_pow_zero,coeff_X_mul_zero,zero_mul,sub_zero,
    coeff_mul_C,coeff_sub,coeff_X_pow,ite_eq_right (by omega),shifted_pow_zero,zero_sub,
    show (-1:R)^m = (-1)^(m-1)*(-1) by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
    mul_neg_one,neg_neg] at h0
  have hz := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h0
  refine ⟨hz,?_⟩
  have h1 := congrArg (fun q : R[X] => q.coeff 1) he
  rw [shifted_hom _ (by omega) (by omega),shifted_pow_one,hz,
    show (X*(X-1)^(m-1-1):R[X]).coeff 1 = ((X-1)^(m-1-1):R[X]).coeff 0 from coeff_X_mul ..,
    shifted_pow_zero,coeff_mul_C,coeff_sub,coeff_X_pow,ite_eq_right (by omega),zero_sub,
    shifted_pow_one,show (-1:R)^(m-1) = (-1)^(m-1-1)*(-1) by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)],Nat.cast_sub (by omega),Nat.cast_one] at h1
  apply mul_left_cancel₀ (pow_ne_zero (m-1-1) (neg_ne_zero.mpr (one_ne_zero : (1:R) ≠ 0)))
  linear_combination -h1

theorem Gamma.absent_entries (g : Gamma a m s k l h u) (hx : x ∈ l+h)
    (ha : ¬ Present x k) :
    pairCoeff a m k l h 0 = (m:R)*signedTop m k l h ∧
    pairCoeff a m k l h 1 = -((m.choose 2:R)*signedTop m k l h) := by
  have hm := g.three
  have h₀ := g.absent_entry hx ha (i := 0) (by omega)
  have h₁ := g.absent_entry hx ha (i := 1) (by omega)
  constructor
  · simpa using h₀
  · rw [pow_one,neg_one_mul,neg_eq_iff_eq_neg] at h₁
    exact h₁

theorem pair_zero (a m k : ℕ) (l h : Multiset RTree) :
    pairCoeff a m k l h 0 = layer (pd (a-k) (m-1) (bigDelta l h)) (m*k) := by
  rw [pairCoeff,polar_part,mix,pd_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,one_mul]

theorem pair_one (a m k : ℕ) (l h : Multiset RTree) :
    pairCoeff a m k l h 1 = ((m-1):ℕ) • layer
      (MvPolynomial.pderiv a (pd (a-k) (m-1-1) (bigDelta l h))) (m*k) := by
  rw [pairCoeff,polar_part,show (m-1).choose 1 = m-1 by simp,mix_succ a _ 0,
    mix,pd_zero,nsmul_eq_mul]

namespace Unmatched
variable (w : Unmatched a m s k l h u)
include w

theorem signed_ne : signedTop m k l h ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) w.nonzero

theorem pure_nonzero : pairCoeff a m k l h 0 ≠ 0 := by
  obtain ⟨y,hy⟩ := w.exists_left
  have hy' : y ∈ l+h := Multiset.mem_add.mpr (.inl hy)
  by_cases hp : Present y k
  · rw [(w.present_entries hy' hp).1]; exact w.signed_ne
  rw [(w.absent_entries hy' hp).1]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by have := w.three; omega)) w.signed_ne

theorem smaller_lt : s < k := by
  by_contra! hk
  have ht := (agree_sub.mpr w.original).iter (a-k) (m-1)
  rw [pd_zero_poly] at ht
  apply w.pure_nonzero
  rw [pair_zero]
  apply layers_agree ht
  have hm : m*k = (m-1)*k+k := by
    have := w.three
    rw [← Nat.succ_mul,show (m-1).succ = m by omega]
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (m-1) (show k ≤ a by have := w.short; omega)
  omega

end Unmatched
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.EarlierMark ===
section
/-! Complete one mark of size a-i and m-1 marks of size a-k.
The factorials for ordered derivatives are retained on both entries.
In particular the repeated size is supplied by completion only once. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv)

def earlierIndex (k s : ℕ) := k-s-1

theorem layer_left (h : Agree n F 0) (A : R) :
    layer (F*A) n = layer F n * layer A 0 :=
  leading_product h (show Agree 0 A 0 from fun _ hi => by omega)

theorem layer_right (h : Agree n F 0) (A : R) :
    layer (A*F) n = layer A 0 * layer F n := by
  rw [mul_comm,layer_left h,mul_comm]

theorem complete_zero (h : Agree n F 0) : complete n F = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [layers_agree h (Finset.mem_range.mp hi),mul_zero]

theorem Gamma.mixed_low (g : Gamma a m s k l h u) (j t : ℕ) :
    Agree (m*k) (mix a (a-k) j t (bigDelta l h)) 0 := by
  have hh := (g.basic.free (j := k) le_rfl (.inr rfl)).cost_pow
    (g.basic.top.cost_pow g.basic.precision j) t
  rw [part_pow,part_pow] at hh
  exact hh.original g.basic.price_le

theorem Gamma.mark_before (g : Gamma a m s k l h u) (hi : i < k)
    (hx : x ∈ l+h) (t : ℕ) :
    mix (a-i) (a-k) 1 t (bigDelta l h) =
      slope (a-i) x * mix a (a-k) 1 t (bigDelta l h) := by
  have hc (y) (hy : y ∈ l+h) : pderiv (a-i) y.Q = slope (a-i) x :=
    g.failure.before.marks i (by omega) y hy x hx
  have he : pderiv (a-i) (bigDelta l h) = slope (a-i) x * pderiv a (bigDelta l h) := by
    rw [bigDelta,map_sub,map_sub,
      common_deriv g.left (fun z hz => hc z (Multiset.mem_add.mpr (.inl hz))),
      common_deriv g.right (fun z hz => hc z (Multiset.mem_add.mpr (.inr hz))),mul_sub]
  have hz : pderiv (a-k) (slope (a-i) x) = 0 :=
    Connected.pderiv_of_degree ((slope_bound (g.maximal x hx) _).trans_lt
      (by have := g.short; omega))
  rw [mix,mix,pd_succ,pd_zero,he,pd_const_mul hz,pd_succ,pd_zero]

namespace Unmatched
variable (w : Unmatched a m s k l h u)
include w

theorem mark_clear : ∀ z ∈ u, z.order < a-k := by
  intro z hz
  have ho := order_le_total hz
  rw [w.totL] at ho
  have := w.smaller_lt
  have := w.short
  omega

theorem low_forest (hi : i < k) (j t : ℕ) :
    mix (a-i) (a-k) j t (delta l h u u) =
    mix (a-i) (a-k) j t (bigDelta l h) * forest u := by
  rw [delta,mix_sub,mix_forest w.mark_clear (by omega),mix_forest w.mark_clear (by omega),
    bigDelta,mix_sub,sub_mul]

theorem earlier_sum (hx : x ∈ l+h) (hi : i = earlierIndex k s) :
    pairCoeff a m k l h 0 + scalar (bit x i) * pairCoeff a m k l h 1 = 0 := by
  have hs := w.smaller_lt
  have hm := w.three
  have hk := w.short
  unfold earlierIndex at hi
  have hil : i < k := by omega
  have hn : m*a+s+1 = 1*(a-i)+(m-1)*(a-k)+m*k := by
    have ht (b : ℕ) : m*b = (m-1)*b+b := by
      rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    have := Nat.mul_le_mul_left (m-1) (show k ≤ a by omega)
    rw [ht a,ht k,one_mul,Nat.mul_sub]
    omega
  have he := mix_complete (delta l h u u) (show 0 < a-i by omega)
    (show 0 < a-k by omega) hn
  have hzero (t : ℕ) : mix (a-i) (a-k) 0 t (bigDelta l h) =
      mix a (a-k) 0 t (bigDelta l h) := by rw [mix,mix,pd_zero,pd_zero]
  have hf (t : ℕ) : Agree (m*k)
      (slope (a-i) x * mix a (a-k) 1 t (bigDelta l h)) 0 := by
    simpa using (Agree.refl (m*k) (slope (a-i) x)).mul (w.mixed_low 1 t)
  have hz := (hf (m-1)).vanish_right (forest u)
  rw [mul_comm (forest u)] at hz
  rw [zero_delta w.toPair,show mix (a-i) (a-k) 1 (m-1) 0 = 0 by simp [mix],
    Nat.sub_self,one_smul,w.low_forest hil,w.low_forest hil,w.low_forest hil,
    hzero,w.mark_before hil hx,w.mark_before hil hx,complete_zero hz,add_zero,
    layer_left (w.mixed_low 0 _),layer_left (hf _),(forest_bound u).2,mul_one,mul_one,
    layer_right (w.mixed_low 1 _),slope_at_zero (w.maximal x hx) (by omega),
    ← mul_smul_comm,eq_comm] at he
  rw [pair_zero,pair_one]
  simpa only [mix,pd_zero,pd_succ,pd_comm] using he

theorem earlier_present (hx : x ∈ l+h) : Present x (earlierIndex k s) := by
  by_contra hn
  have hh := w.earlier_sum hx rfl
  rw [bit,ite_eq_right hn,scalar,map_zero,zero_mul,add_zero] at hh
  exact w.pure_nonzero hh

theorem three_of_missing (hx : x ∈ l+h) (hn : ¬ Present x k) : m = 3 := by
  have hh := w.earlier_sum hx rfl
  obtain ⟨h₀,h₁⟩ := w.absent_entries hx hn
  rw [bit,ite_eq_left (w.earlier_present hx),scalar,map_one,one_mul,h₀,h₁,
    ← sub_eq_add_neg,sub_eq_zero] at hh
  have he : m = m.choose 2 := by exact_mod_cast mul_right_cancel₀ w.signed_ne hh
  have hc := Nat.choose_succ_right_eq m 1
  rw [show m.choose 1 = m by simp,show 1+1 = 2 by rfl,← he] at hc
  have hm := w.three
  have := Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) hc
  omega

end Unmatched

theorem earlier (w : Unmatched a m s k l h u) :
    s < k ∧ (∀ x ∈ l+h, Present x (earlierIndex k s)) ∧
      (m ≠ 3 → ∀ x ∈ l+h, Present x k) :=
  ⟨w.smaller_lt,fun _ hx => w.earlier_present hx,
    fun hm _ hx => by_contra fun hn => hm (w.three_of_missing hx hn)⟩
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Defect ===
section
/-! Choose the first varying upper tree and the last earlier position.
The first varying weight of that tree is bounded by the size of the
intervening segment, including when the earlier position is the root. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {t : ℕ}

def upperLayer (j t : ℕ) (x : RTree) := layer (upper x j).P t

structure Defect (a m s k j b t : ℕ) (l h u : Multiset RTree) : Prop extends
    Unmatched a m s k l h u where
  table : Table (l+h) a
  later : k < j
  cap : (m-1)*j ≤ m*k
  commonBefore : CommonUpper (l+h) (j-1)
  last : ∀ x ∈ l+h, Consecutive x b j
  tpos : 0 < t
  shortSegment : t < j-b
  initialSame : ∀ i < t, Common (l+h) (upperLayer j i)
  initialVaries : ¬ Common (l+h) (upperLayer j t)

namespace Unmatched
variable (w : Unmatched a m s k l h u)
include w

theorem varying_upper : ∃ j, k < j ∧ (m-1)*j ≤ m*k ∧ CommonUpper (l+h) (j-1) ∧
    ¬ Common (l+h) (fun x => code x j) := by
  classical
  have hex : ∃ j, 0 < j ∧ ¬ Common (l+h) (fun x => code x j) := by
    by_contra! hh
    exact w.limit fun j _ hj => hh j hj
  let j := Nat.find hex
  have hj : 0 < j ∧ ¬ Common (l+h) (fun x => code x j) := Nat.find_spec hex
  have hu (i) (hi : i < j) (hp : 0 < i) : Common (l+h) (fun x => code x i) :=
    not_not.mp fun hn => Nat.find_min hex hi ⟨hp,hn⟩
  have hle : j ≤ m*k/(m-1) := by
    by_contra! he
    exact w.limit (fun i hi => hu i (hi.trans_lt he))
  have hm := w.three
  exact ⟨j,lt_of_not_ge (fun he => hj.2 (w.upper j he hj.1)),
    by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hle,
    fun i hi => hu i (by omega),hj.2⟩

theorem defect (ht : Table (l+h) a) :
    ∃ j b t, Defect a m s k j b t l h u := by
  classical
  obtain ⟨j,hj,hc,hu,hv⟩ := w.varying_upper
  have hm := w.three
  have hk := w.positive
  have hb : 2*j < a :=
    (Nat.mul_le_mul_right j (show 2 ≤ m-1 by omega)).trans_lt (hc.trans_lt w.narrow)
  unfold Common at hv
  push Not at hv
  obtain ⟨x,hx,y,hy,hne⟩ := hv
  have he : Present x j ↔ Present y j := iff_of_eq (ht.present w.maximal hb x hx y hy)
  have hp : Present x j := by
    by_contra h0
    exact hne (code_eq_iff.mpr ⟨he,fun h => (h0 h).elim⟩)
  have hdiff : upper x j ≠ upper y j := fun e => hne (code_eq_iff.mpr ⟨he,fun _ => e⟩)
  obtain ⟨b,hb'⟩ := previous hp (by omega)
  have hl (z) (hz : z ∈ l+h) : Consecutive z b j :=
    ht.consecutive w.maximal hb hx hz hb'
  have hx₀ := w.maximal x hx
  have hs := (hu.same hx hy (hx₀.trans (w.maximal y hy).symm)).mono
    (show b ≤ j-1 by have := hb'.2.2.1; omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨i,_,hi,_,hn,_⟩,_⟩ :=
    StanleyM3.Path.path hs hb' (hl y hy) (by omega) hdiff
  have hex : ∃ d, ¬ Common (l+h) (upperLayer j d) := by
    refine ⟨i,fun he => hn.2 ?_⟩
    rw [StanleyM3.Path.layer_sub]
    exact sub_eq_zero.mpr (he x hx y hy)
  have hi' : ¬ Common (l+h) (upperLayer j i) := by
    intro he
    apply hn.2
    rw [StanleyM3.Path.layer_sub]
    exact sub_eq_zero.mpr (he x hx y hy)
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero (fun h0 => by
    have hz := Nat.find_spec hex
    rw [h0] at hz
    exact hz (fun _ _ _ _ => by simp [upperLayer,P_zero]))
  exact ⟨j,b,Nat.find hex,w,ht,hj,hc,hu,hl,hpos,
    (Nat.find_min' hex hi').trans_lt hi,
    fun _ hd => not_not.mp (Nat.find_min hex hd),Nat.find_spec hex⟩

end Unmatched

namespace Defect
variable (w : Defect a m s k j b t l h u)
include w

theorem half : 2*j < a :=
  (Nat.mul_le_mul_right j (show 2 ≤ m-1 by have := w.three; omega)).trans_lt
    (w.cap.trans_lt w.narrow)

theorem present (hx : x ∈ l+h) : Present x j := (w.last x hx).2.1

theorem previous_le (hx : x ∈ l+h) (hi : i < j) (hp : Present x i) : i ≤ b := by
  by_contra! hn
  exact (w.last x hx).2.2.2 i hn hi hp

theorem earlier_le : earlierIndex k s ≤ b := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  exact w.previous_le hx' (by unfold earlierIndex; have := w.later; omega) (w.earlier_present hx')

theorem width : (m-1)*(j-k) ≤ k := by
  rw [Nat.mul_sub]
  have hc := w.cap
  have hm : m*k=(m-1)*k+k := by
    have := w.three
    rw [← Nat.succ_mul,show (m-1).succ = m by omega]
  omega

end Defect
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.NewPosition ===
section
/-! Separate the new summand Q_V from the convolution kernel.
All the remaining summands are common coefficients multiplying
admissible earlier columns. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open scoped Classical
variable {t e : ℕ}

def oldKernel (x : RTree) (j : ℕ) := K x j - (upper x j).Q

def middle (x : RTree) (j : ℕ) :=
  ∑ i ∈ Ico 1 j, K x (j-i) * label i x

def oldPart (x : RTree) (j : ℕ) := oldKernel x j + middle x j

def newMark (j t : ℕ) (x : RTree) :=
  (upper x j).Q - initial (upper x j).P t + label j x

theorem kernel_split (hp : Present x j) (hj : 0 < j) :
    oldKernel x j = ∑ i ∈ Ico 1 j, summand x j i := by
  rw [oldKernel,K_pos _ hj,
    ← add_sum_erase _ _ (mem_Icc.mpr (show 1 ≤ j ∧ j ≤ j from ⟨hj,le_rfl⟩))]
  have he : (Icc 1 j).erase j = Ico 1 j := by
    ext d
    rw [mem_erase,mem_Icc,mem_Ico]
    omega
  rw [he,summand,ite_eq_left hp,Nat.sub_self,invLayer_zero,mul_one,add_sub_cancel_left]

theorem E_split (x : RTree) (hj : 0 < j) (hb : 2*j < x.order) :
    E x j = oldPart x j + (upper x j).Q + label j x := by
  rw [convolution _ hb,sum_range_succ,sum_range_eq_add_Ico _ hj,
    Nat.sub_zero,P_zero,mul_one,Nat.sub_self,K_zero,one_mul,oldPart,oldKernel,middle]
  unfold label
  ring

namespace Defect
variable (w : Defect a m s k j b t l h u)
include w

theorem jpos : 0 < j := w.positive.trans w.later

theorem tj : t < j := lt_of_lt_of_le w.shortSegment (Nat.sub_le ..)

theorem same (hx : x ∈ l+h) (hy : y ∈ l+h) : SameThrough x y (j-1) :=
  w.commonBefore.same hx hy ((w.maximal x hx).trans (w.maximal y hy).symm)

theorem kernel_same (hx : x ∈ l+h) (hy : y ∈ l+h) :
    oldKernel x j = oldKernel y j := by
  rw [kernel_split (w.present hx) w.jpos,kernel_split (w.present hy) w.jpos]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hp,hl⟩ := mem_Ico.mp hi
  have hd : i ≤ j-1 := by omega
  have hs := w.same hx hy
  by_cases hxi : Present x i
  · rw [summand,summand,ite_eq_left hxi,ite_eq_left ((hs.present i hd).mp hxi),
      hs.upper i hd hp hxi,hs.product_eq hd (by rw [w.maximal x hx];have := w.half;omega)]
  rw [summand,summand,ite_eq_right hxi,ite_eq_right (mt (hs.present i hd).mpr hxi)]

theorem middle_eq (hx : x ∈ l+h) (hy : y ∈ l+h) :
    middle y j = ∑ i ∈ Ico 1 j, K x (j-i) * label i y := by
  apply sum_congr rfl
  intro i hi
  have hp := mem_Ico.mp hi
  rw [(w.same hx hy).K_eq (show j-i ≤ j-1 by omega)
    (by rw [w.maximal x hx]; have := w.half; omega)]

theorem old_agree (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree k (oldPart x j) (oldPart y j) := by
  rw [oldPart,oldPart,w.kernel_same hx hy,w.middle_eq hx hy]
  apply (Agree.refl k _).add
  apply agree_sum
  intro i hi
  apply (Agree.refl k _).mul
  by_cases h : i < k
  · rw [show label i x = label i y from w.failure.pref _ h _ hx _ hy]
    exact Agree.refl _ _
  exact fun n hn => (upper_low x (show n < i by omega)).trans (upper_low y (by omega)).symm

theorem E_diff (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i < k) :
    layer (E x j) i-layer (E y j) i = upperLayer j i x-upperLayer j i y := by
  have hij := hi.trans w.later
  rw [E_split _ w.jpos (w.half.trans_eq (w.maximal x hx).symm),
    E_split _ w.jpos (w.half.trans_eq (w.maximal y hy).symm),
    Connected.layer_add,Connected.layer_add,Connected.layer_add,Connected.layer_add,
    w.old_agree hx hy i hi,label,label,upper_low _ hij,upper_low _ hij,
    truncate_Q (upper x j) i (by rw [(w.present hx).upper_order w.jpos]; omega),
    truncate_Q (upper y j) i (by rw [(w.present hy).upper_order w.jpos]; omega), add_zero,add_zero,add_sub_add_left_eq_sub]
  rfl

theorem paid_stage (hi : i ≤ k) (ht : i ≤ t) :
    Stage a m s k j (k-i) l h u := by
  refine ⟨w.toGamma,w.later.le,w.half,Nat.sub_le ..,w.commonBefore,?_⟩
  intro x hx y hy d hd
  rw [Nat.sub_sub_self hi] at hd
  rw [slope,slope,← E_eq (w.maximal x hx),← E_eq (w.maximal y hy),← sub_eq_zero,
    w.E_diff hy hx (by omega),w.initialSame d (by omega) y hy x hx,sub_self]

end Defect
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.PaidMark ===
section
/-! The adjusted mark J and its normalization. Multiplication by p₁ᵉ
represents the bookkeeping factor tᵉ inside the graded ring. It is
nonzero and can be cancelled in the eventual identities. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {t e : ℕ}

def scaled (e : ℕ) (f : RTree → R) (x : RTree) := shift e * f x
def residual (j i : ℕ) (x : RTree) := E x j - initial (E x j) i

namespace Defect
variable (w : Defect a m s k j b t l h u)
include w

theorem old_support (e : ℕ) (hs : Stage a m s k j e l h u) :
    Supports a j e (l+h) (fun x => oldPart x j) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hh : Low j (oldKernel x j) :=
    (low_degree (K_bound x j)).sub
      (low_degree ((bounds (upper x j)).1.trans_eq ((w.present hx').upper_order w.jpos)))
  have hm : Supports a j e (l+h) (fun y => middle y j) := by
    have h : Supports a j e (l+h)
        (fun y => ∑ i ∈ Ico 1 j, K x (j-i) * label i y) := by
      apply Supports.sum (f := fun i y => K x (j-i) * label i y)
      intro i hi
      have hip := (mem_Ico.mp hi).2
      exact (hs.coordinate hip.le (.inl hip)
        (fun d hd => w.commonBefore d (by omega))).scale
        (low_degree ((K_bound _ _).trans (Nat.sub_le ..)))
    exact h.congr (fun y hy => (w.middle_eq hx' hy).symm)
  exact ((hs.constant hh).plus hm).congr (fun z hz => by rw [oldPart,w.kernel_same hx' hz])

theorem prefix_support (e : ℕ) (hs : Stage a m s k j e l h u) :
    Supports a j e (l+h) (fun y => initial (upper y j).P t) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  apply (hs.constant (initial_low (upper x j).P (by have := w.tj; omega : t ≤ j+1))).congr
  intro y hy
  exact sum_congr rfl fun i hi => w.initialSame i (mem_range.mp hi) x hx' y hy

theorem mark_support (hs : Stage a m s k j e l h u) :
    Supports a j e (l+h) (scaled e (newMark j t)) := by
  have hh := (w.old_support e hs).plus (w.prefix_support e hs)
  apply (hs.last_column.minus (hh.scale hs.shift_low)).congr
  intro y hy
  rw [E_split y w.jpos (w.half.trans_eq (w.maximal y hy).symm),scaled,newMark]
  ring

theorem new_first (hx : x ∈ l+h) :
    WeightAt (newMark j t x) t (upperLayer j t x) := by
  have hp := shifted_prefix (x := upper x j) (n := t)
    (by rw [(w.present hx).upper_order w.jpos]; exact w.tj)
  have hb : WeightAt (label j x) t 0 :=
    ⟨agree_zero.mpr fun _ hi => upper_low x (hi.trans w.tj),upper_low x w.tj⟩
  have he := hp.add hb
  rw [add_zero] at he
  exact he

theorem residual_support (hi : i ≤ k) (ht : i ≤ t) :
    Supports a j (k-i) (l+h) (scaled (k-i) (residual j i)) := by
  have hs := w.paid_stage hi ht
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have he (y : RTree) (hy : y ∈ l+h) : initial (E y j) i = initial (E x j) i := by
    apply sum_congr rfl
    intro n hn
    have hh := hs.last x hx' y hy
    rw [Nat.sub_sub_self hi,slope,slope,← E_eq (w.maximal x hx'),← E_eq (w.maximal y hy)] at hh
    exact hh n (mem_range.mp hn)
  apply (hs.last_column.minus (hs.constant (hs.shift_low.mul
    (initial_low (E x j) (by have := w.later;omega : i ≤ j+1))))).congr
  intro y hy
  rw [scaled,residual,he y hy,mul_sub]

end Defect

structure Here (a m s k j b t : ℕ) (l h u : Multiset RTree) : Prop
    extends Defect a m s k j b t l h u where
  here : ∀ x ∈ l+h, Present x k

namespace Here
variable (w : Here a m s k j b t l h u)
include w

theorem after : k ≤ b := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  exact w.previous_le hx' w.later (w.here x hx')

theorem small : t < j-k ∧ t < k := by
  have h₁ := w.shortSegment
  have h₂ := w.after
  have h₃ := w.width
  have h₄ := Nat.mul_le_mul_right (j-k) (show 2 ≤ m-1 by have := w.three; omega)
  omega

theorem stageJ : Stage a m s k j (k-t) l h u := w.paid_stage w.small.2.le le_rfl

theorem j_lead (hx : x ∈ l+h) :
    WeightAt (scaled (k-t) (newMark j t) x) k (scaled (k-t) (upperLayer j t) x) := by
  have ht := (weight_pure (shift_pure (k-t))).mul (w.new_first hx)
  rw [Nat.sub_add_cancel w.small.2.le] at ht
  exact ht

end Here
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Invisible ===
section
/-! A triangular change of coordinates can add a sum of admissible
directions multiplied by coefficients of positive weight. Such a
column has no effect on any first-layer comparison. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {t : Multiset RTree} {f g : RTree → R}

inductive Invisible (a L e : ℕ) (t : Multiset RTree) : (RTree → R) → Prop
  | term {f : RTree → R} {A : R} :
      Supports a L e t f → Low L A → layer A 0 = 0 → Invisible a L e t (fun x => A*f x)
  | plus {f g : RTree → R} :
      Invisible a L e t f → Invisible a L e t g → Invisible a L e t (fun x => f x+g x)
  | congr {f g : RTree → R} :
      Invisible a L e t f → (∀ x ∈ t, f x = g x) → Invisible a L e t g

namespace Invisible

theorem supported (h : Invisible a L e t f) : Supports a L e t f := by
  induction h with
  | term hf ha _ => exact hf.scale ha
  | plus _ _ hf hg => exact hf.plus hg
  | congr _ hh hf => exact hf.congr hh

theorem scale (h : Invisible a L e t f) (ha : Low L A) :
    Invisible a L e t (fun z => A*f z) := by
  induction h with
  | term hf hb h₀ =>
    exact (term hf (ha.mul hb) (by rw [layer_mul_zero_index,h₀,mul_zero])).congr
      (fun _ _ => mul_assoc ..)
  | plus _ _ hf hg => exact (hf.plus hg).congr (fun _ _ => (mul_add ..).symm)
  | congr _ hh hf => exact hf.congr (fun _ hx => congrArg (A * ·) (hh _ hx))

theorem common (w : Stage a m s k L e l h u) (ha : Low L A) (h0 : layer A 0 = 0) :
    Invisible a L e (l+h) (fun _ => A) :=
  (term (w.constant (low_degree (F := 1) (by simp))) ha h0).congr (fun _ _ => mul_one _)

theorem adjust (w : Stage a m s k L e l h u) (hf : Invisible a L e (l+h) f)
    (hg : Supports a L e (l+h) g) (n : ℕ) :
    T (m*k) n l h (fun z => g z+f z) = T (m*k) n l h g := by
  induction hf generalizing g with
  | term ht ha h0 => exact w.stable hg ht ha h0 n
  | plus ht _ ih ih' =>
    exact (T_congr (fun _ _ => (add_assoc ..).symm) _ _).trans
      ((ih' (hg.plus ht.supported)).trans (ih hg))
  | congr _ hh ih =>
    exact (T_congr (fun z hz => congrArg (g z + ·) (hh _ hz).symm) _ _).trans (ih hg)

theorem compare (w : Stage a m s k L e l h u) (hf : Invisible a L e (l+h) f)
    (hg : Supports a L e (l+h) g) {p : RTree → R} (hp : ∀ x ∈ l+h, p x = g x+f x)
    (n : ℕ) : T (m*k) n l h p = T (m*k) n l h g :=
  (T_congr hp _ _).trans (hf.adjust w hg n)

end Invisible

def effSlope (a L e : ℕ) (x : RTree) :=
  shift e * slope (a-L) x - (if e = 0 then (1:R) else 0)

/-- One more (possibly paid) mark, with its common pref removed. -/
structure Probe (a m s k L e : ℕ) (l h u : Multiset RTree)
    (ε : ℚ) (f g : RTree → R) : Prop extends Stage a m s k L e l h u where
  later : k < L
  flag : ∀ z ∈ l+h, bit z k = ε
  support : Supports a L e (l+h) f
  lead : ∀ z ∈ l+h, WeightAt (f z) k (g z)
  change : Invisible a L e (l+h) (fun z => effSlope a L e z - f z)

theorem Here.probe {t : ℕ} (w : Here a m s k j b t l h u) :
    Probe a m s k j (k-t) l h u 1 (scaled (k-t) (newMark j t))
      (scaled (k-t) (upperLayer j t)) := by
  have he := w.small.2
  refine ⟨w.stageJ,w.later,fun z hz => by rw [bit,ite_eq_left (w.here z hz)],
    w.mark_support w.stageJ,fun _ hx => w.j_lead hx,?_⟩
  have hs := (w.old_support _ w.stageJ).plus (w.prefix_support _ w.stageJ)
  have h0 : layer (shift (k-t)) 0 = 0 := layer_pure_zero (shift_pure _) (by omega)
  apply (Invisible.term hs w.stageJ.shift_low h0).congr
  intro y hy
  rw [effSlope,ite_eq_right (by omega),sub_zero,scaled,newMark,slope,
    ← E_eq (w.maximal y hy),E_split _ w.jpos (w.half.trans_eq (w.maximal y hy).symm)]
  ring

end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Probe ===
section
/-! Evaluate the first layer in the original three marks. In the
degree-(m-1) part the maximum mark can be replaced by an earlier
present mark because its constant is also one. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {f g : RTree → R} {ε : ℚ}

def raw (a k L e i : ℕ) (ε z w : ℚ) (x : RTree) : R :=
  scalar w * effSlope a L e x +
    (scalar z*slope (a-k) x + scalar (-1-ε*z)*slope (a-i) x)

def tested (k : ℕ) (f : RTree → R) (z w : ℚ) (x : RTree) :=
  scalar w * f x + baseSlope k z x

def peak (k : ℕ) (g : RTree → R) (z w : ℚ) (x : RTree) :=
  (1+scalar z)*label k x + scalar w*g x

def Prior (l h : Multiset RTree) (k i : ℕ) : Prop :=
  i < k ∧ ∀ x ∈ l+h, Present x i

theorem Gamma.zero_prior (g : Gamma a m s k l h u) : Prior l h k 0 :=
  ⟨g.positive,fun _ _ => present_zero _⟩

theorem Unmatched.prior (w : Unmatched a m s k l h u) :
    Prior l h k (earlierIndex k s) :=
  ⟨by unfold earlierIndex; have := w.positive;omega,fun _ hx => w.earlier_present hx⟩

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem support_at (z w : ℚ) : Supports a L e (l+h) (tested k f z w) :=
  (p.support.scale (low_const _ _)).plus
    (((p.toStage.theta (.inl p.later)).scale (low_const _ _)).minus p.prefix_column)

theorem common_error (hp : Prior l h k i) (z : ℚ) :
    ∃ A, Low L A ∧ layer A 0 = 0 ∧ ∀ y ∈ l+h,
      scalar z*slope (a-k) y + scalar (-1-ε*z)*slope (a-i) y = baseSlope k z y + A := by
  obtain ⟨x,hx⟩ := p.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hs := p.left _ hx
  have hb := p.short
  have hi := hp.1
  have hl := p.later
  let A := scalar z*(slope (a-k) x-label k x) +
    scalar (-1-ε*z)*slope (a-i) x + initial x.P k
  refine ⟨A,?_,?_,?_⟩
  · exact (((low_const _ z).mul
      ((low_degree ((slope_bound hs _).trans (by omega))).sub (low_layer _ (by omega)))).add
      ((low_const _ _).mul (low_degree ((slope_bound hs _).trans (by omega))))).add
        (initial_low _ (by omega))
  · unfold A
    rw [Connected.layer_add,Connected.layer_add,layer_zero_mul (pure_scalar z),
      layer_zero_mul (pure_scalar _),StanleyM3.Path.layer_sub,slope_at_zero hs hb,
      slope_at_zero hs (show 2*i < a by omega),p.flag _ hx',bit,ite_eq_left (hp.2 x hx'),label,
      upper_low x p.positive,initial_const x p.positive]
    simp only [scalar,map_sub,map_neg,map_mul,map_one]
    ring
  intro y hy
  have h₀ : slope (a-i) y = slope (a-i) x :=
    p.failure.before.marks _ (by omega) _ hy _ hx'
  have h₁ : slope (a-k) y = slope (a-k) x-label k x+label k y := by
    linear_combination slope_difference p.toPair p.failure p.common hx' hy
  rw [h₀,h₁,baseSlope,initial_common p.toGamma hy hx']
  unfold A
  ring

theorem raw_eq (hp : Prior l h k i) (n : ℕ) (z w : ℚ) :
    T (m*k) n l h (raw a k L e i ε z w) = T (m*k) n l h (tested k f z w) := by
  obtain ⟨A,ha,h0,he⟩ := p.common_error hp z
  apply Invisible.compare p.toStage
    ((p.change.scale (low_const _ w)).plus (Invisible.common p.toStage ha h0))
    (p.support_at _ _)
  intro y hy
  rw [raw,tested,he y hy]
  ring

theorem tested_lead (hx : x ∈ l+h) (z w : ℚ) :
    WeightAt (shifted (tested k f z w) x) k (peak k g z w x) := by
  have hp := (weight_pure (pure_scalar w)).mul (p.lead x hx)
  rw [Nat.zero_add] at hp
  have he := (base_lead (x := x) (k := k) (by rw [p.maximal x hx]; have := p.short; omega) z).add hp
  unfold shifted at he ⊢
  rw [tested,add_comm (scalar w*_ ),← add_assoc]
  exact he

theorem equation (hp : Prior l h k i) (z w : ℚ) :
    T (m*k) m l h (raw a k L e 0 ε z w) +
      T (m*k) (m-1) l h (raw a k L e i ε z w) =
    product (peak k g z w) l - product (peak k g z w) h := by
  have he (t : Multiset RTree) (ht : t.card = m) (hs : ∀ y ∈ t, y ∈ l+h) :
      layer (product (shifted (tested k f z w)) t) (m*k) = product (peak k g z w) t := by
    rw [← ht]
    exact (weight_product (f := shifted (tested k f z w)) (f' := peak k g z w)
      (fun y hy => p.tested_lead (hs y hy) z w)).value
  rw [p.raw_eq p.zero_prior,p.raw_eq hp,add_comm,← p.at_one (p.support_at z w),
    StanleyM3.Path.layer_sub,he l p.lenL (fun _ hy => Multiset.mem_add.mpr (.inl hy)),
      he h p.lenR (fun _ hy => Multiset.mem_add.mpr (.inr hy))]

end Probe
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Profiles ===
section
/-! Polarization in the new position W, followed by the old mark z.
A profile is the coefficient of W^q with the ordered factorial n!.
Its remaining variable is z. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e t : ℕ} {f g : RTree → R} {ε : ℚ}

def paid (a L e : ℕ) : Op :=
  shift e • part (a-L) - (if e = 0 then part a else 0)

def line (a k i : ℕ) (ε z : ℚ) : Op :=
  scalar z • part (a-k) + scalar (-1-ε*z) • part (a-i)

def block (a m k L e i : ℕ) (l h : Multiset RTree) (n q d : ℕ) : R :=
  (n.choose q : R) * polar (part (a-k)) (part (a-i)) (n-q) (m*k)
    ((paid a L e ^ q) (bigDelta l h)) d

def profile (a m k L e i : ℕ) (l h : Multiset RTree) (ε : ℚ) (n q : ℕ) :=
  homPoly (n-q) (block a m k L e i l h n q) X (-1-C (scalar ε)*X)

def tape (n : ℕ) (f : ℕ → R) : R[X] :=
  ∑ i ∈ range (n+1), C (f i)*X^i

theorem tape_coeff (f : ℕ → R) (hi : i ≤ n) : (tape n f).coeff i = f i := by
  rw [tape,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi)),
    coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j _ hne
  rw [coeff_C_mul_X_pow,ite_eq_right hne.symm]

theorem tape_eval (f : ℕ → R) (n : ℕ) (z : R) :
    (tape n f).eval z = ∑ i ∈ range (n+1), z^i * f i := by
  rw [tape,eval_finsetSum]
  exact sum_congr rfl fun _ _ => by rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm]

def profilePoly (a m k L e i : ℕ) (l h : Multiset RTree) (ε z : ℚ) (n : ℕ) :=
  tape n (fun q => (profile a m k L e i l h ε n q).eval (scalar z))

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem paid_op : Direction a L (price a L e) (paid a L e) := by
  apply p.last_direction.sub
  split
  · exact p.top
  exact Direction.zero

theorem paid_apply (hx : x ∈ l+h) : paid a L e x.Q = effSlope a L e x := by
  rw [paid,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,part_apply,effSlope,slope]
  split
  · rw [part_apply,top_deriv (p.maximal x hx)]
  rfl

theorem line_op (hp : Prior l h k i) (z : ℚ) :
    Direction a L (price a L e) (line a k i ε z) :=
  ((p.free p.cover (.inl p.later)).scale (low_const _ _)).add
    ((p.free (hp.1.trans p.later).le (.inl (hp.1.trans p.later))).scale (low_const _ _))

theorem profile_eval (hp : Prior l h k i) (n q : ℕ) (z : ℚ) :
    (profile a m k L e i l h ε n q).eval (scalar z) =
      polar (paid a L e) (line a k i ε z) n (m*k) (bigDelta l h) q := by
  have hK := p.free p.cover (.inl p.later)
  have hI := p.free (hp.1.trans p.later).le (.inl (hp.1.trans p.later))
  have ht : -1-scalar ε * scalar z = scalar (-1-ε*z) := by simp [scalar]
  rw [profile,homPoly_eval,eval_X,eval_sub,eval_neg,eval_one,eval_mul,eval_C,eval_X,ht,
    polar,mixedPart,line,polar_eq hK hI (low_const L _) (low_const L _)
      (pure_scalar _) (pure_scalar _),homogeneous,homogeneous,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [block,mul_left_comm]

theorem profilePoly_eval (hp : Prior l h k i) (n : ℕ) (z w : ℚ) :
    (profilePoly a m k L e i l h ε z n).eval (scalar w) =
      (n.factorial : R)*T (m*k) n l h (raw a k L e i ε z w) := by
  have ho := p.line_op hp z
  rw [profilePoly,tape_eval]
  have hh := polar_T (f := effSlope a L e)
    (g := fun x => scalar z * slope (a-k) x + scalar (-1-ε*z) * slope (a-i) x)
    p.toPair p.paid_op ho (fun _ hx => p.paid_apply hx)
    (fun _ _ => by rw [line,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul];rfl) w 1 n (m*k)
  simp only [homogeneous,show scalar 1 = 1 from map_one _,one_pow,mul_one,one_mul] at hh
  simp only [p.profile_eval hp]
  exact hh

end Probe
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.ProfileIdentity ===
section
/-! The marked comparison at cost mk, coefficient by coefficient in W.
The x-column is the maximum position in the top degree, and can be
any earlier present position in the next degree. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {f g : RTree → R} {ε : ℚ}

def deltaAt (k : ℕ) (l h : Multiset RTree) (g : RTree → R) (q : ℕ) : R :=
  (linProd (label k) g l - linProd (label k) g h).coeff q

theorem lin_left (g f : RTree → R) (l : Multiset RTree) (A : R) (hj : j ≤ l.card) :
    (linProd (fun z => A*g z) f l).coeff j =
      A^(l.card-j) * (linProd g f l).coeff j := by
  rw [← lin_reverse,coeff_reflect,revAt_le hj,lin_scale,← lin_reverse f,
    coeff_reflect,revAt_le hj]

theorem factorial_prev (hm : 1 ≤ m) : (m:R)*((m-1).factorial:R) = (m.factorial:R) := by
  rw [← Nat.cast_mul]
  exact congrArg Nat.cast (by
    have e := Nat.factorial_succ (m-1)
    rw [Nat.sub_add_cancel hm] at e
    exact e.symm)

theorem profile_degree (a m k L e i : ℕ) (l h : Multiset RTree)
    (ε : ℚ) (n q : ℕ) : (profile a m k L e i l h ε n q).natDegree ≤ n-q := by
  rw [profile,homPoly]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hd : (-1-C (scalar ε)*X : R[X]).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hj' := Finset.mem_range.mp hj
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have hh : ((-1-C (scalar ε)*X : R[X])^(n-q-j)).natDegree ≤
      (n-q-j) * (-1-C (scalar ε)*X : R[X]).natDegree := natDegree_pow_le
  have ht := Nat.mul_le_mul_left (n-q-j) hd
  omega

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem poly_eq (hp : Prior l h k i) (z : ℚ) :
    profilePoly a m k L e 0 l h ε z m + (m:R[X])*profilePoly a m k L e i l h ε z (m-1) =
    C (m.factorial:R) * (linProd (fun x => (1+scalar z) * label k x) g l -
      linProd (fun x => (1+scalar z) * label k x) g h) := by
  apply scalar_ext
  intro w
  rw [eval_add,eval_mul,eval_natCast,p.profilePoly_eval p.zero_prior,p.profilePoly_eval hp,
    eval_mul,eval_C,eval_sub,lin_eval,lin_eval,
    ← mul_assoc (m:R),factorial_prev (by have := p.three;omega),← mul_add,p.equation hp]
  rfl

theorem profile_identity (hp : Prior l h k i) (hq : q < m) :
    profile a m k L e 0 l h ε m q + (m:R[X])*profile a m k L e i l h ε (m-1) q =
      (1+X)^(m-q)*C ((m.factorial:R)*deltaAt k l h g q) := by
  apply scalar_ext
  intro z
  have he := congrArg (fun P : R[X] => P.coeff q) (p.poly_eq hp z)
  rw [coeff_add,coeff_natCast_mul,profilePoly,profilePoly,tape_coeff _ hq.le,
    tape_coeff _ (by omega),coeff_C_mul,coeff_sub,
    lin_left _ _ _ _ (hq.le.trans_eq p.lenL.symm),lin_left _ _ _ _ (hq.le.trans_eq p.lenR.symm),
    p.lenL,p.lenR,← mul_sub,mul_left_comm] at he
  rw [eval_add,eval_mul,eval_natCast,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_C,
    deltaAt,coeff_sub]
  exact he

end Probe
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.BlockWindow ===
section
/-! Weight support of one ordered collection of marks. The last position
carries the extra bookkeeping weight e. The other two have indices
a-i and a-k. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ}

theorem Gamma.big_window (w : Gamma a m s k l h u)
    (hn : layer (bigDelta l h) i ≠ 0) :
    (m-1)*a+s < i ∧ i ≤ m*a := by
  refine ⟨lt_of_not_ge (fun he => hn (layers_agree (agree_sub.mpr w.original)
    (Nat.lt_succ_of_le he))),?_⟩
  apply (le_natDegree_of_ne_zero hn).trans
  rw [bigDelta,map_sub]
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact (forest_bound _).1.trans_eq (by rw [total_equal w.left,w.lenL])
  exact (forest_bound _).1.trans_eq (by rw [total_equal w.right,w.lenR])

theorem layer_after_pd (hn : layer (pd a j F) i ≠ 0) : layer F (j*a+i) ≠ 0 := by
  intro h
  have e := pd_layer F a j (j*a+i)
  rw [h,pd_zero_poly,ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at e
  exact hn e.symm

theorem weight_account (hi : i ≤ a) (hk : k ≤ a) (hl : L ≤ a)
    (hd : d ≤ n-q) (hq : q ≤ n) :
    q*(a-L)+(d*(a-k)+((n-q-d)*(a-i))) + (q*L+d*k+(n-q-d)*i) = n*a := by
  have hz : q+d+(n-q-d) = n := by omega
  calc
    _ = q*((a-L)+L)+d*((a-k)+k)+(n-q-d)*((a-i)+i) := by ring
    _ = _ := by
      rw [Nat.sub_add_cancel hl,Nat.sub_add_cancel hk,Nat.sub_add_cancel hi,
        ← Nat.add_mul,← Nat.add_mul,hz]

namespace Stage
variable (w : Stage a m s k L e l h u)
include w

theorem paid_power (he : 0 < e) (q : ℕ) (F : R) :
    (paid a L e ^ q) F = shift e ^ q * pd (a-L) q F := by
  rw [paid,ite_eq_right he.ne',sub_zero]
  have h₀ : Direction a L (price a L 0) (part (a-L)) :=
    Direction.free (by have := w.half;omega) (Nat.sub_le ..)
      (by omega) (price_last ..)
  rw [h₀.scale_pow w.shift_low,part_pow]

theorem block_value (he : 0 < e) (hi : i < k) (n q d : ℕ) :
    block a m k L e i l h n q d =
    (n.choose q:R)*((n-q).choose d:R) *
      layer (shift e^q * pd (a-i) (n-q-d)
        (pd (a-k) d (pd (a-L) q (bigDelta l h)))) (m*k) := by
  have hb := w.half
  have hk := w.cover
  rw [block,polar_part,w.paid_power he,mix,pd_const_mul
    (w.shift_low.pow q (a-k) (by omega)),pd_const_mul
    (w.shift_low.pow q (a-i) (by omega)),mul_assoc]

theorem block_interval (he : 0 < e) (hi : i < k) (hq : q ≤ n) (hd : d ≤ n-q)
    (hn : block a m k L e i l h n q d ≠ 0) :
    (m-1)*a+s+(q*(L+e)+d*k+(n-q-d)*i) < n*a+m*k ∧
    n*a+m*k ≤ m*a+(q*(L+e)+d*k+(n-q-d)*i) := by
  rw [w.block_value he hi] at hn
  have ht := right_ne_zero_of_mul hn
  rw [mul_comm,split_pure (pure_pow (shift_pure _) _)] at ht
  split at ht
  · next hc =>
    have hh := w.big_window (layer_after_pd (layer_after_pd (layer_after_pd
      (left_ne_zero_of_mul ht))))
    have ha := w.half
    have hk := w.cover
    have hw := weight_account (by omega : i ≤ a) (by omega : k ≤ a) (by omega : L ≤ a) hd hq
    rw [Nat.mul_add q,Nat.mul_comm q e]
    omega
  exact (ht rfl).elim

end Stage
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.Forbidden ===
section
/-! The top marked row is divisible by z^(m-2q). Replacing the maximum
index by the earlier one forces (1+z)^(q+1) in the neighboring row.
These two coprime factors jointly exceed the available degree. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {t : ℕ}

theorem excess_contradiction {P Q : R[X]} (hP : P.natDegree ≤ m-q)
    (hQ : Q.natDegree ≤ m-1-q) (hq : 2*q < m)
    (hd : X^(m-2*q) ∣ P) (he : (1+X)^(q+1) ∣ Q)
    (hs : P + (m:R[X])*Q = (1+X)^(m-q) * C A) : A = 0 := by
  have hc : IsCoprime (X:R[X]) (1+X) := ⟨-1,1,by ring⟩
  have hpow : IsCoprime (X^(m-2*q):R[X]) ((1+X)^(q+1)) := hc.pow
  have hh : (1+X)^(q+1) ∣ P := by
    have hz : (1+X)^(q+1) ∣ P + (m:R[X])*Q := by
      rw [hs]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    have := dvd_sub hz (dvd_mul_of_dvd_right he (m:R[X]))
    rwa [add_sub_cancel_right] at this
  have hx : (1+X:R[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (eval (0:R)) h
    simp at h0
  have hz : P = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt (hpow.mul_dvd hd hh)
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hx),natDegree_X_pow,
      natDegree_pow,add_comm (1:R[X]),← C_1,natDegree_X_add_C,mul_one]
    omega
  rw [hz,zero_add] at hs
  by_contra hne
  have hn := natDegree_mul_le (p := (m:R[X])) (q := Q)
  rw [hs,natDegree_mul (pow_ne_zero _ hx) (C_ne_zero.mpr hne),natDegree_C,natDegree_pow, add_comm (1:R[X]),← C_1,natDegree_X_add_C,natDegree_natCast] at hn
  omega

namespace Here
variable (w : Here a m s k j b t l h u)
include w

theorem upper_forbidden (hp : 0 < q) (hq : 2*q < m) (hd : d < m-2*q) :
    block a m k j (k-t) 0 l h m q d = 0 := by
  by_contra hn
  have ht := w.small
  have h₀ := w.stageJ.block_interval (by omega) w.positive (by omega) (by omega) hn
  let r := j-k-t
  have hr : j+(k-t) = 2*k+r := by unfold r; omega
  have hrk : q*r < k := by
    have hx := Nat.mul_lt_mul_of_pos_left (show r < j-k by
      unfold r;have := w.tpos; omega) hp
    exact hx.trans_le ((Nat.mul_le_mul_right _ (by omega : q ≤ m-1)).trans w.width)
  have hm := Nat.mul_le_mul_right k (show d+2*q+1 ≤ m by omega)
  rw [Nat.add_mul,Nat.add_mul,one_mul,two_mul,Nat.add_mul] at hm
  rw [hr,Nat.mul_add,two_mul k,Nat.mul_add] at h₀
  omega

theorem lower_forbidden (hp : 0 < q) (hq : 2*q < m) (hd : d ≤ m-1-q)
    (hbig : m-1-q-d ≤ q) :
    block a m k j (k-t) (earlierIndex k s) l h (m-1) q d = 0 := by
  by_contra hn
  have ht := w.small
  have h₀ := (w.stageJ.block_interval (by omega) w.prior.1 (by omega) hd hn).1
  let r := j-k-t
  let c := m-1-q-d
  have hr : j+(k-t) = 2*k+r := by unfold r; omega
  have hrp : 1 ≤ q*r := Nat.mul_pos hp (show 0 < r by unfold r;omega)
  have hi : earlierIndex k s+1+s = k := by unfold earlierIndex;have := w.smaller_lt;omega
  have hc : c*k + earlierIndex k s + 1 ≤ q*k+q*r+c*earlierIndex k s := by
    by_cases hz : c = 0
    · have hk := Nat.mul_le_mul_right k (show 1 ≤ q from hp)
      rw [one_mul] at hk
      rw [hz,zero_mul,zero_mul]
      omega
    have h₁ := Nat.mul_le_mul_right k (show c ≤ q from hbig)
    have h₂ := Nat.mul_le_mul_right (earlierIndex k s) (show 1 ≤ c from Nat.pos_of_ne_zero hz)
    rw [one_mul] at h₂
    omega
  have hm : m*k = c*k+q*k+d*k+k := by
    rw [← Nat.add_mul,← Nat.add_mul,← Nat.succ_mul]
    congr 1
    unfold c; omega
  rw [hr,Nat.mul_add,two_mul k,Nat.mul_add] at h₀
  unfold c at hc hm
  omega

theorem delta_zero (hp : 0 < q) (hq : 2*q < m) :
    deltaAt k l h (scaled (k-t) (upperLayer j t)) q = 0 := by
  have he := w.probe.profile_identity w.prior (show q < m by omega)
  apply (mul_eq_zero.mp (excess_contradiction (profile_degree ..) (profile_degree ..)
    hq _ _ he)).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · unfold profile homPoly
    apply Finset.dvd_sum
    intro d _
    by_cases hd : d < m-2*q
    · rw [w.upper_forbidden hp hq hd,map_zero,mul_zero]
      exact dvd_zero _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (not_lt.mp hd)) _) _
  unfold profile homPoly
  apply Finset.dvd_sum
  intro d hd
  by_cases hb : m-1-q-d ≤ q
  · rw [w.lower_forbidden hp hq (Nat.le_of_lt_succ (Finset.mem_range.mp hd)) hb,
      map_zero,mul_zero]
    exact dvd_zero _
  have hdv : (1+X:R[X]) ∣ -1-C (scalar 1)*X := by
    refine ⟨-1,?_⟩
    rw [scalar,map_one,map_one]
    ring
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_trans (pow_dvd_pow _ (not_le.mp hb)) (pow_dvd_pow_of_dvd hdv _)) _) _

theorem second_lower_zero (hm : m ≤ 4) :
    profile a m k j (k-t) 0 l h 1 (m-1) 2 = 0 := by
  unfold profile homPoly
  apply Finset.sum_eq_zero
  intro d hd
  have ht := w.small
  have hd' := Finset.mem_range.mp hd
  have hz : block a m k j (k-t) 0 l h (m-1) 2 d = 0 := by
    by_contra hn
    have h₀ := (w.stageJ.block_interval (by omega) w.positive
      (by have := w.three; omega) (by omega) hn).1
    have := Nat.mul_le_mul_right k hm
    omega
  rw [hz,map_zero,mul_zero]

end Here
end StanleyM3.Pairing
end

-- === StanleyM3.Pairing.RootProfile ===
section
/-! On the leading labels, all elementary functions below the top
degree agree. Translation by the value in a chosen row therefore gives
the entire opposite product with a minus sign. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {f g : RTree → R} {ε : ℚ}

theorem leading_sel (w : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f)
    (hg : ∀ x ∈ l+h, WeightAt (f x) k (g x)) (hj : j < m) :
    sel g l j = sel g h j := by
  have he (s : Multiset RTree) (hs : ∀ x ∈ s, x ∈ l+h) :
      layer (sel f s j) (j*k) = sel g s j := by
    have hh := lin_leading (l := s) (g := fun _ => 1) (g' := fun _ => 1) (i := 0)
      (f := f) (f' := g) (fun _ _ => ⟨fun _ h => by omega,by simp [layer]⟩)
      (fun x hx => hg x (hs _ hx)) j
    simpa only [linProd,map_one,sel,mul_zero,zero_add] using hh.value
  rw [← he l (fun _ hx => Multiset.mem_add.mpr (.inl hx)),
    ← he h (fun _ hx => Multiset.mem_add.mpr (.inr hx))]
  exact w.sel_agree hf j _ (Nat.mul_lt_mul_of_pos_right hj w.positive)

theorem shift_labels (p : Pair a m s l h u u) (hs : ∀ j < m, sel g l j = sel g h j)
    (A : R) :
    product (fun x => g x - A) l - product (fun x => g x - A) h =
    product g l-product g h := by
  have he : linProd g (fun _ => 1) l-linProd g (fun _ => 1) h =
      C (product g l - product g h) := by
    ext i : 2
    rw [coeff_sub]
    by_cases hi : i = 0
    · rw [hi,lin_zero,lin_zero,coeff_C_zero]
    rw [coeff_C,ite_eq_right hi]
    by_cases hm : i ≤ m
    · rw [lin_sel _ _ (hm.trans_eq p.lenL.symm),lin_sel _ _ (hm.trans_eq p.lenR.symm),
        p.lenL,p.lenR,hs _ (by omega),sub_self]
    rw [coeff_eq_zero_of_natDegree_lt ((lin_degree _ _ _).trans_lt (by rw [p.lenL];omega)),
      coeff_eq_zero_of_natDegree_lt ((lin_degree _ _ _).trans_lt (by rw [p.lenR];omega)),sub_self]
  have ht := congrArg (eval (-A)) he
  rw [eval_sub,lin_eval,lin_eval,eval_C] at ht
  simpa only [mul_one,sub_eq_add_neg] using ht

def relative (f : RTree → R) (x y : RTree) := f y-f x

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem selected (z : ℚ) (hj : j < m) :
    sel (fun x => label k x + scalar z * g x) l j =
      sel (fun x => label k x + scalar z * g x) h j := by
  apply leading_sel p.toStage
    ((p.toStage.theta (.inl p.later)).plus (p.support.scale (low_const _ z))) _ hj
  intro x hx
  have he := (weight_pure (pure_scalar z)).mul (p.lead x hx)
  rw [Nat.zero_add] at he
  exact (weight_pure (layer_pure x.P k)).add he

theorem relative_product (hx : x ∈ l) :
    linProd (label k) g l - linProd (label k) g h =
      -linProd (relative (label k) x) (relative g x) h := by
  apply scalar_ext
  intro z
  let F := fun y => label k y + scalar z * g y
  have hz : product (fun y => F y-F x) l = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,sub_self _⟩)
  have ht := shift_labels p.toPair (fun _ hj => p.selected z hj) (F x)
  change product (fun y => F y-F x) l - product (fun y => F y-F x) h = _ at ht
  rw [hz,zero_sub] at ht
  rw [eval_sub,lin_eval,lin_eval,eval_neg,lin_eval,← ht]
  have he : (fun y => F y-F x) =
      (fun y => relative (label k) x y + scalar z * relative g x y) := by
    funext y
    unfold F relative
    ring
  rw [he]

theorem relative_delta (hx : x ∈ l) (q : ℕ) :
    deltaAt k l h g q =
      -(linProd (relative (label k) x) (relative g x) h).coeff q := by
  rw [deltaAt,p.relative_product hx,coeff_neg]

end Probe
end StanleyM3.Pairing
end

end
