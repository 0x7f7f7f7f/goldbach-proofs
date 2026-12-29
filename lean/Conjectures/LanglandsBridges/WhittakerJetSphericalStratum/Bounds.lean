import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Tower
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

noncomputable section
open scoped Classical
namespace WJS.Tower
variable {M : ℕ} {I k : Type} [Field k] [Fintype I]
  (L : ℕ → Endo I k) {F : ℕ → (Grid M I → k) → I → k}

abbrev Param (L : ℕ → Endo I k) (M : ℕ) :=
  Σ q : ↥(Finset.Ico 1 M), Fin (nullity (L q.val))

def pack (x : Grid M I → k) (b : Param L M) :=
  (coords (L b.1.val)).encode (row x ⟨b.1.val,(Finset.mem_Ico.mp b.1.prop).2⟩) b.2

lemma regular_pack (M : ℕ) : Regular (pack L (M := M)) := by
  intro b
  exact ((linear_poly (coords (L b.1.val)).encode).comp
    (regular_row ⟨b.1.val,(Finset.mem_Ico.mp b.1.prop).2⟩)) b.2

lemma read (hF : ∀ j, Regular (F j)) (w : Grid M I) :
    ∃ g : (Param L M → k) → k, Poly g ∧ ∀ x ∈ tower L F, g (pack L x) = x w := by
  by_cases h : w.1.val = 0
  · exact ⟨_,poly_const 0,fun x hx => (hx.1 w h).symm⟩
  have small (b : Grid M I) : ∃ g : (Param L M → k) → k, Poly g ∧
      ∀ x ∈ tower L F, g (pack L x) = cut x w.1.val b := by
    by_cases hb : b.1.val < w.1.val
    · obtain ⟨g,hg,he⟩ := read hF b
      exact ⟨g,hg,fun x hx => by rw [he x hx,cut,ite_eq_left hb]⟩
    · exact ⟨_,poly_const 0,fun x _ => by rw [cut,ite_eq_right hb]⟩
  choose G hG hE using small
  let y := fun (z : Param L M → k) (b : Grid M I) => G b z
  have hy : Regular y := fun b => hG b
  let q : ↥(Finset.Ico 1 M) := ⟨w.1.val,Finset.mem_Ico.mpr ⟨by omega,w.1.isLt⟩⟩
  let v := fun (z : Param L M → k) (i : Fin (nullity (L w.1.val))) => z ⟨q,i⟩
  have hv : Regular v := fun i => poly_var (⟨q,i⟩ : Param L M)
  let c := coords (L w.1.val)
  refine ⟨_, (((linear_poly c.embed).comp hv) w.2).add
    (((linear_poly c.solve).comp ((hF w.1.val).comp hy)) w.2),?_⟩
  intro x hx
  have he : y (pack L x) = cut x w.1.val := funext fun b => hE b x hx
  change c.embed (v (pack L x)) w.2 + c.solve (F w.1.val (y (pack L x))) w.2 = _
  rw [he,← hx.2 w.1 (by omega)]
  exact congrFun (c.restore (row x w.1)) w.2
termination_by w.1.val
decreasing_by exact hb

variable [Infinite k]

lemma upper (hF : ∀ j, Regular (F j)) :
    dimension (tower L F) ≤ (↑((∑ j ∈ Finset.Ico 1 M, nullity (L j) : ℕ) : ENat) : WithBot ENat) := by
  choose G hG hE using read L hF
  let g := fun (z : Param L M → k) (w : Grid M I) => G w z
  have hg : Regular g := fun w => hG w
  have hdim := dim_retract (S := tower L F) (T := Set.univ)
    (regular_pack L M) hg (fun _ _ => Set.mem_univ _) (fun x hx => funext fun w => hE w x hx)
  have hc : Fintype.card (Param L M) = ∑ j ∈ Finset.Ico 1 M, nullity (L j) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_attach (Finset.Ico 1 M) (fun j => nullity (L j))
  rwa [dim_space,hc] at hdim

lemma lower (hM : 2 ≤ M) (h : (tower L F).Nonempty) :
    (↑(nullity (L (M-1)) : ENat) : WithBot ENat) ≤ dimension (tower L F) := by
  obtain ⟨x,hx⟩ := h
  let j : Fin M := ⟨M-1,by omega⟩
  let c := coords (L (M-1))
  let f := fun z => put x (M-1) (row x j + c.embed z)
  let g := fun y => c.encode (row y j - row x j)
  have hf : Regular f := regular_put _ (fun _ => poly_const _)
    (fun i => (poly_const _).add (linear_poly c.embed i))
  have hg : Regular g := (linear_poly c.encode).comp
    (fun i => (regular_row j i).sub (poly_const _))
  have he (z) : f z ∈ tower L F := by
    dsimp only [f]
    rw [fibre hM hx,map_add,c.vanish,add_zero]
    exact hx.2 j (show 0 < M-1 by omega)
  have hl (z) : g (f z) = z := by
    have hr : row (f z) j = row x j + c.embed z := row_put x j _
    dsimp only [g]
    rw [hr,add_sub_cancel_left,c.recover]
  have hdim := dim_retract (S := Set.univ) hf hg (fun z _ => he z) (fun z _ => hl z)
  rwa [dim_space,Fintype.card_fin] at hdim

end WJS.Tower
