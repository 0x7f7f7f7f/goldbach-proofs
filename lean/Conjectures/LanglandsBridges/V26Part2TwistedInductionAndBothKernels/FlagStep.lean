import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.FlagCover

/-! Triangular reduction. The inverse flag shows that the truncated column
is nonzero and perpendicular to all previously treated hyperbolic pairs. -/
noncomputable section
namespace TJ.Flag
open LiuInert LiuInert.Inert LiuInert.IW
open Topology
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n m : ℕ}
  {g : G →* M k n} {H : Subgroup G}
namespace Data
variable (D : Data g H m)

open scoped Classical

def Stage (l : ℕ) (a : G) :=
  ∀ i : Fin m, i.val < l → ∀ t, t ∉ D.rows (i.val+1) → g a t (e (D.tag i)) = 0

def cut (l : ℕ) (t : I n) : ℕ := if t ∈ D.rows l then 0 else 1

theorem inv_zero {l : ℕ} {a : G} (ha : D.Stage l a)
    (j) (hj : j ∈ D.rows l) (t) (ht : t ∉ D.rows l) : g a⁻¹ t j = 0 := by
  have hp : (g a).BlockTriangular (D.cut l) := by
    intro i r h
    by_cases hi : i ∈ D.rows l
    · simp [cut,hi] at h
    by_cases hr : r ∈ D.rows l
    · obtain ⟨u,hu,rfl⟩ := hr
      exact ha u hu i (fun h' => hi (D.rows_mono hu h'))
    simp [cut,hr,hi] at h
  exact tri_inv D.hg hp (by simp [cut,hj,ht])

theorem stage_inv {l : ℕ} {a : G} (ha : D.Stage l a) : D.Stage l a⁻¹ := by
  intro i hi t ht
  exact D.inv_zero (l:=i.val+1) (fun j hj => ha j (hj.trans_le hi))
    _ ((D.e_rows i _).mpr (Nat.lt_succ_self _)) t ht

theorem col_perp {i : Fin m} {a : G} (ha : D.Stage i.val a) :
    Perp ((g a).mulVec (D.E i)) (D.old i) := by
  rw [D.old_iff]
  intro j hj
  rw [E,mul_std,padj D.hg,epol]
  exact (mul_std (g a⁻¹) (f (D.tag i)) (e (D.tag j))).trans
    (D.inv_zero ha _ ((D.e_rows j _).mpr hj) _ (D.f_out _ _))

theorem col_ne {i : Fin m} {a : G} (ha : D.Stage i.val a) :
    (g a).mulVec (D.E i) - part (D.rows i.val) ((g a).mulVec (D.E i)) ≠ 0 := by
  let x := (g a).mulVec (D.E i)
  intro he
  have h : (g a⁻¹).mulVec x (e (D.tag i)) = 0 := by
    rw [Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ D.rows i.val
    · rw [D.inv_zero ha j hj _ (by rw [e_rows];exact lt_irrefl _),zero_mul]
    have hx : x j = 0 := (congrFun (sub_eq_zero.mp he) j).trans
      (Set.indicator_of_notMem hj _)
    rw [hx,mul_zero]
  dsimp only [x] at h
  rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec,
    E,std_ap,ite_eq_left rfl] at h
  exact one_ne_zero h

theorem scale_one (x : P k n) (hx : x ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ‖c • x‖ = 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have he : ‖x‖ = ‖x i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ j)))
    (norm_le_pi_norm x i)
  have hn : ‖x i‖ ≠ 0 := he ▸ norm_ne_zero_iff.mpr hx
  exact ⟨(x i)⁻¹,inv_ne_zero (norm_ne_zero_iff.mp hn),by
    rw [norm_smul,norm_inv,he,inv_mul_cancel₀ hn]⟩

theorem normalized {i : Fin m} {a : G} (h : a ∈ H) (ha : D.Stage i.val a) :
    ∃ c : k, c ≠ 0 ∧ c • ((g a).mulVec (D.E i) -
      part (D.rows i.val) ((g a).mulVec (D.E i))) ∈ D.shell i := by
  let x := (g a).mulVec (D.E i)
  let y := part (D.rows i.val) x
  obtain ⟨c,hc,hn⟩ := scale_one _ (D.col_ne ha)
  have hx : Perp x (D.old i) := D.col_perp ha
  have hy : Perp y (D.old i) := by
    rw [old_iff]
    intro j _
    exact Set.indicator_of_notMem (D.f_out _ _) _
  have hq : Q x = 0 := (mq D.hg a _).trans (D.eq_zero i)
  refine ⟨c,hc,D.T.smul_mem _ (D.T.sub_mem (D.stable a h _ (D.left i)) (D.er_mem i x)),
    ?_,(hx.sub hy).smul c,?_,hn⟩
  · change Q (c • (x-y)) = _
    rw [Q_smul,Q_sub,hq,pol_swap x y,D.erpol i x x hx,D.erQ i x]
    simp
  intro j hj
  rw [Pi.smul_apply,Pi.sub_apply,part,Set.indicator_of_mem ((D.e_rows j i.val).mpr hj),
    sub_self,smul_zero]

theorem fixes {i : Fin m} {x : P k n} {u : G} (hu : D.Moves i x u)
    {v : P k n} (hv : ∀ t, t ∉ D.rows i.val → v t = 0) : (g u).mulVec v = v := by
  rw [← expand_std v,Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t ∈ D.rows i.val
  · obtain ⟨j,hj,rfl⟩ := ht
    rw [Matrix.mulVec_smul,show (g u).mulVec (std (e (D.tag j))) = _ from hu.2 _ hj,E]
  rw [hv t ht,zero_smul,Matrix.mulVec_zero]

theorem advance {i : Fin m} {a u : G} (ha : D.Stage i.val a)
    {c : k} (hc : c ≠ 0) (hu : D.Moves i (c • ((g a).mulVec (D.E i) -
      part (D.rows i.val) ((g a).mulVec (D.E i)))) u) : D.Stage (i.val+1) (u*a) := by
  intro j hj t ht
  have hc' : g (u*a) t (e (D.tag j)) = (g u).mulVec ((g a).mulVec (D.E j)) t := by
    rw [map_mul,Matrix.mulVec_mulVec,E,mul_std]
  rw [hc']
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
  · have hf : (g u).mulVec ((g a).mulVec (D.E j)) = (g a).mulVec (D.E j) := by
      apply D.fixes hu
      intro r hr
      rw [E,mul_std]
      exact ha j h r (fun hy => hr (D.rows_mono h hy))
    rw [hf,E,mul_std,ha j h t ht]
  have hj' : j = i := Fin.ext h
  subst j
  have hf : ∀ y : P k n, (g u).mulVec (part (D.rows i.val) y) = part (D.rows i.val) y :=
    fun _ => D.fixes hu (fun _ ht => Set.indicator_of_notMem ht _)
  have hh := hu.1
  rw [Matrix.mulVec_smul,Matrix.mulVec_sub,hf] at hh
  have he := congrFun hh t
  have nt : t ≠ e (D.tag i) := fun h' => ht ⟨i,Nat.lt_succ_self _,h'⟩
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,part,Set.indicator_of_notMem
    (fun ht' => ht (D.rows_mono (Nat.le_succ _) ht')),sub_zero,E,std_ap,ite_eq_right nt] at he
  exact (mul_eq_zero.mp he).resolve_left hc

end Data
end TJ.Flag
