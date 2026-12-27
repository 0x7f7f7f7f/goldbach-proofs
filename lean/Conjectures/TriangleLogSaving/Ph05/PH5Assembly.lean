import Conjectures.TriangleLogSaving.Ph05.PH5Coordinates
import Conjectures.TriangleLogSaving.Ph05.PH5Exclusion
import Conjectures.TriangleLogSaving.Ph05.PH5Funnel
import Conjectures.TriangleLogSaving.Ph05.PH5Groups
import Conjectures.TriangleLogSaving.Ph05.PH5Kernel
import Conjectures.TriangleLogSaving.Ph05.PH5RouteCheck
import Conjectures.TriangleLogSaving.Ph05.PH5Stationary
import Conjectures.TriangleLogSaving.Ph05.PH5Strategy
import Conjectures.TriangleLogSaving.Ph05.PH5Three

/- Keep lists and predicates abstract when extracting a single row of a
   checked array. In particular no traversal of an instantiated menu is
   necessary in the symbolic part of the proof. -/
namespace F.PH5Route
open F.PH5Layout (doubleMenu tripleMenu pool)

theorem pick (xs : List (List ℕ)) (rule : List ℕ → ℕ → Prop)
    [∀ z n, Decidable (rule z n)] (read : ℕ → ℕ)
    (checked : (xs.zipIdx.all fun z => decide (rule z.1 (read z.2))) = true)
    {Z : List ℕ} (hz : Z ∈ xs) : ∃ n, rule Z n := by
  obtain ⟨i,hi⟩ := index_exists hz
  exact ⟨read i, of_decide_eq_true (List.all_eq_true.mp checked (Z,i) hi)⟩

theorem pickColumn (xs : List ℕ) (cols : ℕ → List (List ℕ))
    (rule : List ℕ → ℕ → Prop) [∀ z n, Decidable (rule z n)] (read : ℕ → ℕ → ℕ)
    (checked : ∀ x ∈ xs, ((cols x).zipIdx.all fun z => decide (rule z.1 (read x z.2))) = true)
    {Z : List ℕ} (hz : Z ∈ xs.flatMap cols) : ∃ n, rule Z n := by
  obtain ⟨x,hx,hz'⟩ := List.mem_flatMap.mp hz
  exact pick (cols x) rule (read x) (checked x hx) hz'

theorem allD (d : Fin 4) : ∀ x ∈ pool, checkedD d x = true := by
  fin_cases d
  · exact d0
  · exact d1
  · exact d2
  exact d3

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem lookupD (d : Fin 4) {Z : List ℕ} :
    Z ∈ doubleMenu → ∃ n, doubleRule d Z n :=
  pickColumn pool column (doubleRule d)
    (fun x i => (dw d >>> (26*(start x + i))) % 2^26) (allD d)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem lookupT (a : Fin 6) {Z : List ℕ} :
    Z ∈ tripleMenu → ∃ n, tripleRule a Z n :=
  pick tripleMenu (tripleRule a) (fun i => (tw a >>> (39*i)) % 2^39) (allT a)

end F.PH5Route

/- Complete dispatch for q = 408. The small exceptions are checked in both
   orientations of the passive pair. -/
namespace F.PH5Layout
open Finset
open F.PH5Merge (Rows optimum exchanges)
open F.PH5Route (lookupD lookupT)

def da (d : Fin 4) : ℕ := ![44,631,443,665] d
def db (d : Fin 4) : ℕ := ![664,442,630,43] d
def tri (a : Fin 6) : List ℕ :=
  ![[43,441,630],[43,441,632],[43,665,441],[43,665,630],[443,630,43],[443,630,441]] a

theorem labels :
    (∀ A ∈ doubles, ∃ d : Fin 4, A = [da d,db d]) ∧
    (∀ d, [da d,db d] ∈ doubles ∧ anchors d.castSucc = [da d,db d]) ∧
    (∀ A ∈ triples, ∃ a : Fin 6, A = tri a) ∧
    (∀ a : Fin 6, a ≠ 0 → (∀ x ∈ anchors (PH5Route.ti a), x ∈ tri a) ∧
      PH5Route.extra a ∈ tri a) := by
  decide +kernel

def branch (d : Fin 4) (h : ℕ) (Z : List ℕ) (n : ℕ) : Prop :=
  (n = 0 ∧ badCases (da d) (db d) h Z = true) ∨
  (n ∈ [43,44,442,443] ∧ n ∉ [da d,db d] ∧ PH5Exception.exceptional h n Z = true) ∨
  (n % 8192 ∈ [4692,4693] ∧ n % 8192 ≠ h+4681 ∧
    PH5Route.key d.castSucc ((n % 8192) :: Z) (n >>> 13))

instance (d : Fin 4) (h : ℕ) (Z : List ℕ) (n : ℕ) : Decidable (branch d h Z n) := by
  unfold branch
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem branch_table : ∀ d : Fin 4, ∀ t ∈ PH5Route.holes d,
    branch d 11 t.1 t.2.1 ∧ branch d 12 t.1 t.2.2 := by decide +kernel

theorem common_data {v h : ℕ} {Z : List ℕ} (hv : PH5Route.common v Z) :
    v ∈ options ∧ v ∈ pool ∧ v ≠ h+4681 ∧ v ∉ Z ∧ ∀ x ∈ Z, room v x := by
  have all : ∀ v ∈ [2,4,8,9,13,14,15,17,20,23,25,27,32,54,55,63,67,86,87,157,193],
      v ∈ options ∧ v ∈ pool ∧ v < 4681 := by decide +kernel
  obtain ⟨opt,hp,lt⟩ := all _ hv.1
  refine ⟨opt,hp,by omega,hv.2.1,fun x hx => ?_⟩
  by_cases hn : v = 8
  · exact .inr (hv.2.2 hn x hx)
  exact .inl hn

theorem regularD (bank : KeysValid) {d : Fin 4} {p : Port} {j v i : ℕ} {Z : List ℕ}
    (hk : PH5Route.key d.castSucc (v::Z) i) :
    free (mainBoard p j v [da d,db d] Z) → safe pos (mainBoard p j v [da d,db d] Z) := by
  refine from_key bank hk.1 ?_ ?_
  · rw [(labels.2.1 d).2]
    exact fun _ h => h
  intro x hx
  exact .inr (List.mem_cons.mp (hk.rows x hx)).symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem exceptionD (bank : KeysValid) (alt : AltValid) {H : Rows} {p : Port}
    {h j n : ℕ} {d : Fin 4} {Z : List ℕ} (ho : H ∈ optimum)
    (sp : Split H p h 408 j) (gr : Groups H [da d,db d] Z)
    (rd : Ready 408 [da d,db d] Z) (ex : branch d h Z n) : exchanges H := by
  rcases ex with ⟨_,bad⟩|⟨opt,ne,valid⟩|⟨opt,ne,hk⟩
  · exact (exclusion ho sp gr bad).elim
  · exact alternate ho sp gr rd (labels.2.1 d).1 opt ne (from_alternate alt sp.hj valid)
  have good : ∀ x ∈ [4692,4693], x ∈ options ∧ x ∉ pool ∧ x ≠ 8 := by decide +kernel
  obtain ⟨ok,away,no⟩ := good _ opt
  exact standard_exchange ho sp gr rd ok ne (fun hx => away (gr.extras _ hx))
    (fun _ _ => .inl no) (regularD bank hk)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem exchangeDouble (bank : KeysValid) (alt : AltValid) {H : Rows} {p : Port}
    {h j : ℕ} {A Z : List ℕ} (ho : H ∈ optimum)
    (sp : Split H p h 408 j) (gr : Groups H A Z) (rd : Ready 408 A Z)
    (ha : A ∈ doubles) (hz : Z ∈ doubleMenu) : exchanges H := by
  obtain ⟨d,rfl⟩ := labels.1 A ha
  obtain ⟨n,hn⟩ := lookupD d hz
  rcases hn with ⟨_,t,ht,et⟩|⟨hv,hk⟩
  · subst Z
    have both := branch_table d t ht
    rcases sp.hh with rfl|rfl
    · exact exceptionD bank alt ho sp gr rd both.1
    exact exceptionD bank alt ho sp gr rd both.2
  obtain ⟨ok,_,ne,fresh,hr⟩ := common_data (h := h) hv
  exact standard_exchange ho sp gr rd ok ne fresh hr (regularD bank hk)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem exchangeTriple (bank : KeysValid) (third : ThirdValid) {H : Rows} {p : Port}
    {h j : ℕ} {A Z : List ℕ} (ho : H ∈ optimum)
    (sp : Split H p h 408 j) (gr : Groups H A Z) (rd : Ready 408 A Z)
    (ha : A ∈ triples) (hz : Z ∈ tripleMenu) : exchanges H := by
  obtain ⟨a,rfl⟩ := labels.2.2.1 A ha
  obtain ⟨n,hv,special,ordinary⟩ := lookupT a hz
  obtain ⟨ok,hp,ne,fresh,hr⟩ := common_data (h := h) hv
  refine standard_exchange ho sp gr rd ok ne fresh hr ?_
  by_cases he : a = 0
  · subst a
    have len : 3 + Z.length = 5 := gr.length
    obtain ⟨y,z,rfl⟩ := List.length_eq_two.mp (show Z.length = 2 by omega)
    obtain ⟨hb,hc,eb,ec⟩ := special rfl
    refine from_two bank third (gr.extras y (by simp)) (gr.extras z (by simp)) hp hb hc ?_ ?_
    · simpa only [List.cons_append,List.nil_append,List.toFinset_cons,List.toFinset_nil,
        Finset.insert_empty] using eb
    simpa only [List.cons_append,List.nil_append,List.toFinset_cons,List.toFinset_nil,
      Finset.insert_empty] using ec
  obtain ⟨sub,mem⟩ := labels.2.2.2 a he
  have hkey := ordinary he
  refine from_key bank hkey.1 sub ?_
  intro x hx
  rcases List.mem_cons.mp (hkey.rows x hx) with rfl|rest
  · exact .inl mem
  exact .inr (List.mem_cons.mp rest).symm

end F.PH5Layout

/- First use the structural restrictions on optimum boards, then pass the
   resulting menu entries to the appropriate replacement construction. -/
namespace F.PH5Layout
open F.PH5Merge (Rows act optimum exchanges)
open F.PH5Support (keyCount keySet coef Reject extra_available extra_subset
  coordinates_of_subset)

def Approved : Prop :=
  ∀ (a : Fin 5) (i : ℕ), i < keyCount a → Reject a (keySet a i) (coef a)

def SpecialValid : Prop :=
  ∀ (H : Rows) (p : Port) (h j : ℕ) (Z : List ℕ), H ∈ optimum →
    Split H p h 424 j → Groups H [43,665,630] Z → Z ∈ specialMenu → exchanges H

theorem allKeys (approved : Approved) : KeysValid := by
  intro a i hi
  exact ⟨extra_available hi,coordinates_of_subset a (extra_subset hi),approved a i hi⟩

theorem allThird : ThirdValid := by
  intro M y z v hf hy hz hv co co' r r' base sub
  exact PH5Support.safe_three hf hy hz hv co co' r r' base sub

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem assemble (approved : Approved) (alt : AltValid)
    (special : SpecialValid) (H : Rows) (ho : H ∈ optimum) (ha : (act H).card = 9) :
    exchanges H := by
  have hl : limited H := PH5Reduce.limit ho ha
  obtain ⟨ini,low⟩ := anchor ho hl
  obtain ⟨p,hp⟩ := passive ho ha hl
  obtain ⟨h,q,j,sp⟩ := split ho ha hl hp low
  obtain ⟨A,Z,gr⟩ := groups ho hl sp ini
  have rd := ready ho hl sp gr
  rcases F.PH5Layout.cases sp gr rd with ⟨rfl,hA,hZ⟩|⟨rfl,hA,hZ⟩|⟨rfl,rfl,hZ⟩
  · exact exchangeDouble (allKeys approved) alt ho sp gr rd hA hZ
  · exact exchangeTriple (allKeys approved) allThird ho sp gr rd hA hZ
  exact special H p h j Z ho sp gr hZ

end F.PH5Layout
