import Conjectures.LanglandsBridges.TenParameterContactChart.Terms
import Conjectures.LanglandsBridges.TenParameterContactChart.BasicTail

/-! Integral evaluation on a pair of weighted variables. -/
noncomputable section
namespace TC.Calc
open MvPolynomial (X C bind₁)

abbrev PairMon := ℤ × ℕ × ℕ

variable {R : Type} [CommRing R]

def val (m : PairMon) : A R :=
  C (m.1 : R) * X xi ^ m.2.1 * X yi ^ m.2.2

def prodMon (a b : PairMon) : PairMon :=
  (a.1*b.1, a.2.1+b.2.1, a.2.2+b.2.2)

theorem val_prodMon (a b : PairMon) : (val (prodMon a b) : A R) = val a * val b := by
  simp only [prodMon,val,Int.cast_mul,map_mul,pow_add]
  ring

def insertMon (m : PairMon) : List PairMon → List PairMon
  | [] => if m.1 = 0 then [] else [m]
  | p :: s =>
    if m.2 = p.2 then
      if m.1 + p.1 = 0 then s else (m.1+p.1,p.2) :: s
    else p :: insertMon m s

def norm : List PairMon → List PairMon
  | [] => []
  | m :: s => insertMon m (norm s)

def total (L : List PairMon) : A R := (L.map val).sum

@[simp] theorem total_nil : (total [] : A R) = 0 := rfl
@[simp] theorem total_cons (p : PairMon) (L : List PairMon) :
    (total (p::L) : A R) = val p + total L := by simp [total]

theorem total_insertMon (m : PairMon) (L : List PairMon) :
    (total (insertMon m L) : A R) = val m + total L := by
  induction L with
  | nil =>
    rw [insertMon]
    split
    · rename_i hm
      simp [val,hm]
    · rw [total_cons]
  | cons p L ih =>
    rw [insertMon,total_cons]
    split
    · rename_i hp
      have hs : (val (m.1+p.1,p.2) : A R) = val m + val p := by
        simp only [val, hp, Int.cast_add, map_add,add_mul]
      split
      · rename_i h
        rw [h] at hs
        have hz : (val (0,p.2) : A R) = 0 := by simp [val]
        rw [hz] at hs
        rw [← add_assoc,← hs,zero_add]
      · rw [total_cons,hs,add_assoc]
    · rw [total_cons,ih,add_left_comm]

theorem total_norm (L : List PairMon) : (total (norm L) : A R) = total L := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [norm,total_insertMon,ih,total_cons]

def sec (W : Fin 57 → PairMon) : I → A R :=
  Sum.elim (fun _ => 0) fun j => val (W j)

def convert (W : Fin 57 → PairMon) (p : ℤ × Mon) : PairMon :=
  p.2.foldr (fun j q => prodMon (W j) q) (p.1,0,0)

theorem convert_eq (W : Fin 57 → PairMon) (p : ℤ × Mon) :
    val (convert W p) = bind₁ (sec W) ((p.1 : A R) * word p.2) := by
  obtain ⟨c,m⟩ := p
  induction m with
  | nil => simp [convert,val]
  | cons j m ih =>
    change val (prodMon (W j) (convert W (c,m))) =
      bind₁ (sec W) ((c : A R) * word (j::m))
    rw [val_prodMon,ih]
    simp only [word_cons,map_mul,v,MvPolynomial.bind₁_X_right,sec,Sum.elim_inr]
    ring

theorem section_eval (W : Fin 57 → PairMon) (t : Terms) :
    bind₁ (sec W) (eval t : A R) = total (norm (t.map (convert W))) := by
  rw [total_norm]
  induction t with
  | nil => simp
  | cons p t ih =>
    rw [eval_cons,map_add,ih,List.map_cons,total_cons,convert_eq]

end TC.Calc
