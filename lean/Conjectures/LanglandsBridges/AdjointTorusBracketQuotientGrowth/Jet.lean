import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Jacobian
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Meeting

noncomputable section
open scoped Classical
open MvPolynomial
namespace ATQ.Geometry

variable {K ι V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- A polynomial family with specified constant and linear terms. -/
def Jet (F : (ι → K) → V) (x : V) (v : ι → V) : Prop :=
  F 0 = x ∧ ∀ p : Module.Dual K V, ∃ q : MvPolynomial ι K,
    (∀ t, eval t q = p (F t)) ∧ ∀ i, eval (0 : ι → K) (pderiv i q) = p (v i)

theorem jet_const (x : V) : Jet (fun _ : ι → K => x) x (fun _ => 0) := by
  exact ⟨rfl,fun p => ⟨C (p x),fun _ => by simp,fun _ => by simp⟩⟩

variable {F G : (ι → K) → V} {x y : V} {v w : ι → V}

theorem Jet.add (h : Jet F x v) (h' : Jet G y w) :
    Jet (fun t => F t + G t) (x+y) (fun i => v i + w i) := by
  refine ⟨by simp only [h.1,h'.1],fun p => ?_⟩
  obtain ⟨a,ha,ha'⟩ := h.2 p
  obtain ⟨b,hb,hb'⟩ := h'.2 p
  exact ⟨a+b,fun t => by rw [map_add,ha,hb,map_add],
    fun i => by rw [map_add,map_add,ha',hb',map_add]⟩

theorem Jet.map (h : Jet F x v) (L : Module.End K V) :
    Jet (fun t => L (F t)) (L x) (fun i => L (v i)) :=
  ⟨by simp only [h.1],fun p => h.2 (p.comp L)⟩

theorem Jet.scale (h : Jet F x v) (r : MvPolynomial ι K) (hr : eval (0 : ι → K) r = 0) :
    Jet (fun t => eval t r • F t) 0
      (fun i => eval (0 : ι → K) (pderiv i r) • x) := by
  refine ⟨by simp only [hr,zero_smul],fun p => ?_⟩
  obtain ⟨q,hq,_⟩ := h.2 p
  exact ⟨r*q,fun t => by rw [map_mul,hq,map_smul,smul_eq_mul],
    fun i => by rw [pderiv_mul,map_add,map_mul,map_mul,hr,hq,h.1,zero_mul,add_zero,
      map_smul,smul_eq_mul]⟩

theorem Jet.coord (h : Jet F x v) (j : ι) :
    Jet (fun t => t j • F t) 0 (fun i => if i = j then x else 0) := by
  have h' := h.scale (X j) (by simp)
  simpa only [eval_X,pderiv_X,Pi.single_apply,apply_ite,map_one,map_zero,ite_smul,one_smul,
    zero_smul,eq_comm] using h'

theorem Jet.quadratic (h : Jet F x v) (j : ι) :
    Jet (fun t => t j • (t j • F t)) 0 (fun _ => 0) := by
  simpa using (h.coord j).coord j

theorem Jet.linear [Fintype ι] (v : ι → V) (x : V) :
    Jet (fun t : ι → K => x + ∑ j, t j • v j) x v := by
  have h (s : Finset ι) :
      Jet (fun t : ι → K => x + ∑ j ∈ s, t j • v j) x
        (fun i => if i ∈ s then v i else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using (jet_const (K := K) (ι := ι) x)
    | @insert j s hj ih =>
      have h' := ih.add ((jet_const (K := K) (ι := ι) (v j)).coord j)
      simp only [add_zero] at h'
      have he : (fun i => (if i ∈ s then v i else 0) + (if i = j then v j else 0)) =
          (fun i => if i ∈ insert j s then v i else 0) := by
        funext i
        by_cases e : i = j
        · subst i; simp [hj]
        · simp [e]
      rw [he] at h'
      simpa only [Finset.sum_insert hj,add_comm (_ • v j),← add_assoc] using h'
  simpa using h Finset.univ

variable [Fintype ι] [CharZero K] [IsAlgClosed K]

theorem Jet.meeting (B : Module.Basis ι K V) (h : Jet F x B) (h' : Jet G y B)
    {p : MvPolynomial ι K} (hp : p ≠ 0) :
    ∃ s t : ι → K, eval s p ≠ 0 ∧ F s = G t := by
  choose f hf hd using fun i => h.2 (B.coord i)
  choose g hg he using fun i => h'.2 (B.coord i)
  have h1 := independent (f := f) (fun i j => by
    rw [hd,Module.Basis.coord_apply,Module.Basis.repr_self_apply])
  have h2 := independent (f := g) (fun i j => by
    rw [he,Module.Basis.coord_apply,Module.Basis.repr_self_apply])
  obtain ⟨s,t,hs,ht⟩ := meet h1 h2 hp
  refine ⟨s,t,hs,B.ext_elem fun i => ?_⟩
  exact (hf i s).symm.trans ((ht i).trans (hg i t))

end ATQ.Geometry
