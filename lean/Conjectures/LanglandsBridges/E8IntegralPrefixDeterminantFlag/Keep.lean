import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Plane
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Minor
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Triangle
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Levi

noncomputable section
namespace Flag8.Lab
open Matrix EIC
variable {l : Lab} {K : Type} [Field K] {w : Dim → J} {a : L} {M : Mat K}

abbrev Keep (l : Lab) (M : Mat K) := l.Roots (fun a => a 3 ≤ 0) M

theorem X_strict (l : Lab) (ha : Rt a) (t : K) (i j : J)
    (h : l.X a t i j ≠ (1 : Mat K) i j) :
    ht (l.root j) * ht a < ht (l.root i) * ht a := by
  have hp := sq_pos_of_ne_zero (bruhatRoots.ht_ne a ha)
  rcases X_support i j h with he|he
  · rw [sub_eq_iff_eq_add.mp he,ht_add]; nlinarith
  rw [sub_eq_iff_eq_add.mp he,ht_add,ht_add]; nlinarith

theorem X_keep (hw : l.plane ν w) (ha : Rt a) (hc : a 3 ≤ 0) (t : K) :
    ∃ C : Block K, l.X a t * pick (K:=K) w = pick (K:=K) w * C ∧ C.det = 1 := by
  refine ⟨(l.X a t).submatrix w w,?_,?_⟩
  · refine (mul_pick (l.X a t) w).trans ?_
    ext i j
    rw [submatrix_apply,id_eq]
    refine Eq.trans ?_ (pick_mul w ((l.X a t).submatrix w w) i j).symm
    by_cases hi : i ∈ Set.range w
    · obtain ⟨r,rfl⟩ := hi
      simp only [submatrix_apply,hw.1.eq_iff,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    have hn (k : Dim) : i ≠ w k := fun h => hi ⟨k,h.symm⟩
    simp only [hn,ite_false,Finset.sum_const_zero]
    by_contra hz
    have he : l.X a t i (w j) ≠ (1 : Mat K) i (w j) := by
      rw [Matrix.one_apply,ite_eq_right (hn j)]
      exact hz
    have hlow : -2 ≤ ip (l.root i) ν := by
      rcases l.cases_root i with hi|hi
      · rw [hi,ip_zero_left]; decide
      exact hw.layer.low _ hi
    apply hi
    rw [hw.2]
    have hj := hw.label j
    rw [ν_ip] at hlow hj ⊢
    rcases X_support i (w j) he with hx|hx <;>
      have hx' := congrFun hx 3 <;> simp only [Pi.sub_apply,Pi.add_apply] at hx' <;> omega
  · apply det_strict _ (fun i => ht (l.root (w i)) * ht a)
    · intro i
      rw [submatrix_apply]
      by_contra h
      have h' : l.X a t (w i) (w i) ≠ (1 : Mat K) (w i) (w i) := by simpa using h
      exact lt_irrefl _ (l.X_strict ha t _ _ h')
    intro i j he hn
    apply l.X_strict ha t
    rw [Matrix.one_apply,ite_eq_right (hw.1.ne he)]
    exact hn

theorem keep (h : l.Keep M) (hw : l.plane ν w) :
    ∃ C : Block K, M * pick (K:=K) w = pick (K:=K) w * C ∧ C.det = 1 := by
  induction h with
  | one =>
    exact ⟨1,(Matrix.one_mul (pick (K:=K) w)).trans (Matrix.mul_one _).symm,det_one⟩
  | @step a t M ha hc _ ih =>
    obtain ⟨C,e,hC⟩ := ih
    obtain ⟨D,f,hD⟩ := X_keep hw ha hc t
    refine ⟨D*C,?_,by rw [det_mul,hC,hD,mul_one]⟩
    let E := pick (K:=K) w
    calc
      l.X a t * M * E = l.X a t * (M * E) := Matrix.mul_assoc _ _ _
      _ = l.X a t * (E * C) := congrArg (fun Y : Frame K => l.X a t * Y) e
      _ = l.X a t * E * C := (Matrix.mul_assoc _ _ _).symm
      _ = E * D * C := congrArg (fun Y : Frame K => Y * C) f
      _ = E * (D * C) := Matrix.mul_assoc _ _ _

variable {k : Type} [Field k] [CharP (F k) 3] {B n : Mat (F k)}

theorem shift_outside (h : l.Wd eligible B) (hn : l.Outside n) :
    ∃ r, l.Outside r ∧ n*B = B*r := by
  induction h generalizing n with
  | one => exact ⟨_,hn,by simp⟩
  | @step a t M ha ht _ ih =>
    have hs (b : L) (hb : Rt b) (he : extNeg b) :
        b ≠ -a ∧ (Rt (a+b) → extNeg (a+b)) := by
      obtain ⟨_,h6,h7,_⟩ := ht
      refine ⟨?_,?_⟩
      · intro h
        rcases he.2 with he|he <;> simp [h,h6,h7] at he
      intro hr
      rw [neg_iff hr,Pi.add_apply,Pi.add_apply,h6,h7,zero_add,zero_add]
      exact (neg_iff hb).mp he
    obtain ⟨N,hN,e⟩ := X_move hn ha hs (-t)
    have e' : n * l.X a t = l.X a t * N := by
      have h := congrArg (fun Y : Mat (F k) => l.X a t * Y * l.X a t) e
      rw [← mul_assoc,l.X_add ha,add_neg_cancel,l.X_zero,one_mul,
        mul_assoc,mul_assoc N,l.X_add ha,neg_add_cancel,l.X_zero,mul_one] at h
      exact h
    obtain ⟨r,hr,er⟩ := ih hN
    exact ⟨r,hr,by rw [← mul_assoc,e',mul_assoc,er,mul_assoc]⟩

end Flag8.Lab
