import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Triangle
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Diag
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Marks

noncomputable section
open scoped Classical
namespace Flag8.Lab
open EIC Matrix
variable {k : Type} [Field k] (l : Lab) {d : L} {n p : Mat (F k)}

def source (i : J) : F k := if ht (l.root i) = -1 then 1 else 0
def target (c : k) (i : J) := l.source i +
  (if l.root i = beta then (HahnSeries.single (3 : ℤ) c : F k) else 0)

theorem T_vec (d : L) (v : J → F k) (i : J) :
    (l.T d *ᵥ v) i = mono (3 * ip (l.root i) d) * v i := by
  simp only [T,mulVec,dotProduct,diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

variable {l}
theorem stable (c : k) (hn : l.Outside n) (i : J) (hi : levi (l.root i)) :
    (n *ᵥ l.target c) i = l.target c i := by
  have he : depth (l.root i) = 0 := by
    change l.root i 6 + l.root i 7 = 0
    rw [hi.1,hi.2,zero_add]
  have hm : (n *ᵥ l.target c) i = ((1 : Mat (F k)) *ᵥ l.target c) i := by
    simp only [mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hz : l.target c j = 0
    · rw [hz,mul_zero,mul_zero]
    have hs : depth (l.root j) ≤ 0 := by
      by_cases h : ht (l.root j) = -1
      · rcases l.cases_root j with hj|hj
        · rw [hj,map_zero]
        have h' : ht (l.root j) < 0 := by omega
        exact add_nonpos (rt_neg_coord hj h' 6) (rt_neg_coord hj h' 7)
      by_cases hb : l.root j = beta
      · rw [hb]; decide +kernel
      exact (hz (by simp [target,source,h,hb])).elim
    rw [(lowerDepth hn).eq i j (Or.inl (by rw [map_sub,he]; omega))]
  rw [hm,one_mulVec]

theorem arc_back (hp : l.Arc p) : ∃ q, l.Arc q ∧ p * q = 1 :=
  hp.reverse (fun _ _ hz => ⟨(base k).neg_mem hz.1,(reg k).neg_mem hz.2⟩)

theorem neg_back (hn : l.Neg n) : ∃ q, l.Neg q ∧ n * q = 1 :=
  hn.reverse (fun _ _ hz => ⟨hz.1,(base k).neg_mem hz.2⟩)

theorem frame_inv {q r : Mat (F k)} (hn : n * r = 1) (hp : p * q = 1) (l : Lab) (d : L) :
    (n * l.T d * p)⁻¹ = q * (l.T (-d) * r) := by
  have h : n * l.T d * p * (q * (l.T (-d) * r)) = 1 := by
    rw [← mul_assoc, mul_assoc _ p q, hp, mul_one,
      ← mul_assoc, mul_assoc n, l.TT, add_neg_cancel, l.T_zero, mul_one, hn]
  exact Matrix.inv_eq_right_inv h

theorem small_from_entries {c : k} (hc : c ≠ 0)
    (hr : ∀ u, Rt u → levi u → mono (3 * -ip u d) * l.target c (l.j u) ∈ reg k) :
    Small d := by
  constructor
  · intro i hi
    have he : levi (-e i) := by
      have h6 : i ≠ 6 := by intro h; subst i; simp at hi
      have h7 : i ≠ 7 := by intro h; subst i; simp at hi
      simp [levi,e,h6,h7]
    have hm := hr (-e i) (rt_neg (rt_e i)) he
    have hb : -e i ≠ beta := by
      intro h
      have hh : ht beta = 11 := by decide +kernel
      have := congrArg ht h
      rw [ht_neg,ht_e,hh] at this
      omega
    simp [target,source,l.root_j (rt_neg (rt_e i)),ht_neg,ht_e,hb,
      ip_neg_left,mono_reg] at hm
    unfold m
    omega
  · have hm := hr beta β_rt ⟨rfl,rfl⟩
    have hh : ht beta = 11 := by decide +kernel
    simp only [target,source,l.root_j β_rt,hh,show ¬ (11:ℤ) = -1 by decide,ite_false,
      ite_true,zero_add,mono,HahnSeries.single_mul_single,one_mul,single_reg hc] at hm
    omega

def regular (v : J → F k) := ∀ i, v i ∈ reg k

theorem cancel_vec {q : Mat (F k)} (hp : l.Arc p) (eq : p*q = 1)
    (v : J → F k) (h : regular (q *ᵥ v)) : regular v := by
  have h' : regular (p *ᵥ (q *ᵥ v)) := arc_vec hp (v:=q *ᵥ v) h
  rw [mulVec_mulVec,eq,one_mulVec] at h'
  exact h'

theorem shifted_target {r : Mat (F k)} (hr : l.Neg r) (d : L) (c : k)
    (u : L) (hu : Rt u) (hs : levi u) :
    (l.T (-d) *ᵥ (r *ᵥ l.target c)) (l.j u) = mono (3 * -ip u d) * l.target c (l.j u) := by
  rw [l.T_vec,stable c (outside hr) (l.j u)
    (by rw [l.root_j hu]; exact hs),l.root_j hu,ip_neg_right]

theorem small_reduced {q r : Mat (F k)} {c : k} (hc : c ≠ 0)
    (hp : l.Arc p) (eq : p*q = 1) (hr : l.Neg r)
    (h : regular ((q * (l.T (-d) * r)) *ᵥ l.target c)) : Small d := by
  rw [← mulVec_mulVec,← mulVec_mulVec] at h
  have hv := cancel_vec hp eq (l.T (-d) *ᵥ (r *ᵥ l.target c)) h
  apply small_from_entries (l:=l) hc
  intro u hu hs
  rw [← shifted_target hr d c u hu hs]
  exact hv (l.j u)

theorem integral_small {c : k} (hc : c ≠ 0) (hn : l.Neg n) (hp : l.Arc p)
    (h : regular ((n * l.T d * p)⁻¹ *ᵥ l.target c)) : Small d := by
  obtain ⟨q,hq,eq⟩ := arc_back hp
  obtain ⟨r,hr,er⟩ := neg_back hn
  rw [frame_inv er eq l d] at h
  exact small_reduced hc hp eq hr h

end Flag8.Lab
