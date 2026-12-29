import Mathlib
import Conjectures.LanglandsBridges.ExceptionalOpenCoadjointOrbit.SourceTwo
import Conjectures.LanglandsBridges.ExceptionalOpenCoadjointOrbit.Geometry

section
namespace LiuOpen.E8
open ECO
def Cart : Fin 8 → Vec 8 := ![![2, -1, -1, 0, -1, 0, 0, 0], ![-1, 2, 0, 0, 0, 0, 0, 0], ![-1, 0, 2, -1, 0, 0, 0, 0], ![0, 0, -1, 2, 0, 0, 0, 0], ![-1, 0, 0, 0, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0], ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]
set_option maxHeartbeats 2400000 in
theorem cart_eq : ∀ i j,charge i (e j)=Cart i j := by decide +kernel
set_option maxHeartbeats 1800000 in
def longest : List (Fin 8 × Vec 8) :=
  [(0, ![-1, 2, 2, 1, 2, 1, 1, 1]),
   (1, ![1, -2, 2, 1, 2, 1, 1, 1]),
   (2, ![3, -2, -2, 3, 2, 1, 1, 1]),
   (3, ![3, -2, 1, -3, 2, 1, 1, 1]),
   (4, ![5, -2, 1, -3, -2, 3, 1, 1]),
   (5, ![5, -2, 1, -3, 1, -3, 4, 1]),
   (6, ![5, -2, 1, -3, 1, 1, -4, 5]),
   (7, ![5, -2, 1, -3, 1, 1, 1, -5]),
   (0, ![-5, 3, 6, -3, 6, 1, 1, -5]),
   (1, ![-2, -3, 6, -3, 6, 1, 1, -5]),
   (2, ![4, -3, -6, 3, 6, 1, 1, -5]),
   (3, ![4, -3, -3, -3, 6, 1, 1, -5]),
   (4, ![10, -3, -3, -3, -6, 7, 1, -5]),
   (5, ![10, -3, -3, -3, 1, -7, 8, -5]),
   (6, ![10, -3, -3, -3, 1, 1, -8, 3]),
   (7, ![10, -3, -3, -3, 1, 1, -5, -3]),
   (0, ![-10, 7, 7, -3, 11, 1, -5, -3]),
   (1, ![-3, -7, 7, -3, 11, 1, -5, -3]),
   (2, ![4, -7, -7, 4, 11, 1, -5, -3]),
   (3, ![4, -7, -3, -4, 11, 1, -5, -3]),
   (4, ![15, -7, -3, -4, -11, 12, -5, -3]),
   (5, ![15, -7, -3, -4, 1, -12, 7, -3]),
   (6, ![15, -7, -3, -4, 1, -5, -7, 4]),
   (7, ![15, -7, -3, -4, 1, -5, -3, -4]),
   (0, ![-15, 8, 12, -4, 16, -5, -3, -4]),
   (1, ![-7, -8, 12, -4, 16, -5, -3, -4]),
   (2, ![5, -8, -12, 8, 16, -5, -3, -4]),
   (3, ![5, -8, -4, -8, 16, -5, -3, -4]),
   (4, ![21, -8, -4, -8, -16, 11, -3, -4]),
   (5, ![21, -8, -4, -8, -5, -11, 8, -4]),
   (6, ![21, -8, -4, -8, -5, -3, -8, 4]),
   (7, ![21, -8, -4, -8, -5, -3, -4, -4]),
   (0, ![-21, 13, 17, -8, 16, -3, -4, -4]),
   (1, ![-8, -13, 17, -8, 16, -3, -4, -4]),
   (2, ![9, -13, -17, 9, 16, -3, -4, -4]),
   (3, ![9, -13, -8, -9, 16, -3, -4, -4]),
   (4, ![25, -13, -8, -9, -16, 13, -4, -4]),
   (5, ![25, -13, -8, -9, -3, -13, 9, -4]),
   (6, ![25, -13, -8, -9, -3, -4, -9, 5]),
   (7, ![25, -13, -8, -9, -3, -4, -4, -5]),
   (0, ![-25, 12, 17, -9, 22, -4, -4, -5]),
   (1, ![-13, -12, 17, -9, 22, -4, -4, -5]),
   (2, ![4, -12, -17, 8, 22, -4, -4, -5]),
   (3, ![4, -12, -9, -8, 22, -4, -4, -5]),
   (4, ![26, -12, -9, -8, -22, 18, -4, -5]),
   (5, ![26, -12, -9, -8, -4, -18, 14, -5]),
   (6, ![26, -12, -9, -8, -4, -4, -14, 9]),
   (7, ![26, -12, -9, -8, -4, -4, -5, -9]),
   (0, ![-26, 14, 17, -8, 22, -4, -5, -9]),
   (1, ![-12, -14, 17, -8, 22, -4, -5, -9]),
   (2, ![5, -14, -17, 9, 22, -4, -5, -9]),
   (3, ![5, -14, -8, -9, 22, -4, -5, -9]),
   (4, ![27, -14, -8, -9, -22, 18, -5, -9]),
   (5, ![27, -14, -8, -9, -4, -18, 13, -9]),
   (6, ![27, -14, -8, -9, -4, -5, -13, 4]),
   (7, ![27, -14, -8, -9, -4, -5, -9, -4]),
   (0, ![-27, 13, 19, -9, 23, -5, -9, -4]),
   (1, ![-14, -13, 19, -9, 23, -5, -9, -4]),
   (2, ![5, -13, -19, 10, 23, -5, -9, -4]),
   (3, ![5, -13, -9, -10, 23, -5, -9, -4]),
   (4, ![28, -13, -9, -10, -23, 18, -9, -4]),
   (5, ![28, -13, -9, -10, -5, -18, 9, -4]),
   (6, ![28, -13, -9, -10, -5, -9, -9, 5]),
   (7, ![28, -13, -9, -10, -5, -9, -4, -5]),
   (0, ![-28, 15, 19, -10, 23, -9, -4, -5]),
   (1, ![-13, -15, 19, -10, 23, -9, -4, -5]),
   (2, ![6, -15, -19, 9, 23, -9, -4, -5]),
   (3, ![6, -15, -10, -9, 23, -9, -4, -5]),
   (4, ![29, -15, -10, -9, -23, 14, -4, -5]),
   (5, ![29, -15, -10, -9, -9, -14, 10, -5]),
   (6, ![29, -15, -10, -9, -9, -4, -10, 5]),
   (7, ![29, -15, -10, -9, -9, -4, -5, -5]),
   (0, ![-29, 14, 19, -9, 20, -4, -5, -5]),
   (1, ![-15, -14, 19, -9, 20, -4, -5, -5]),
   (2, ![4, -14, -19, 10, 20, -4, -5, -5]),
   (3, ![4, -14, -9, -10, 20, -4, -5, -5]),
   (4, ![24, -14, -9, -10, -20, 16, -5, -5]),
   (5, ![24, -14, -9, -10, -4, -16, 11, -5]),
   (6, ![24, -14, -9, -10, -4, -5, -11, 6]),
   (7, ![24, -14, -9, -10, -4, -5, -5, -6]),
   (0, ![-24, 10, 15, -10, 20, -5, -5, -6]),
   (1, ![-14, -10, 15, -10, 20, -5, -5, -6]),
   (2, ![1, -10, -15, 5, 20, -5, -5, -6]),
   (3, ![1, -10, -10, -5, 20, -5, -5, -6]),
   (4, ![21, -10, -10, -5, -20, 15, -5, -6]),
   (5, ![21, -10, -10, -5, -5, -15, 10, -6]),
   (6, ![21, -10, -10, -5, -5, -5, -10, 4]),
   (7, ![21, -10, -10, -5, -5, -5, -6, -4]),
   (0, ![-21, 11, 11, -5, 16, -5, -6, -4]),
   (1, ![-10, -11, 11, -5, 16, -5, -6, -4]),
   (2, ![1, -11, -11, 6, 16, -5, -6, -4]),
   (3, ![1, -11, -5, -6, 16, -5, -6, -4]),
   (4, ![17, -11, -5, -6, -16, 11, -6, -4]),
   (5, ![17, -11, -5, -6, -5, -11, 5, -4]),
   (6, ![17, -11, -5, -6, -5, -6, -5, 1]),
   (7, ![17, -11, -5, -6, -5, -6, -4, -1]),
   (0, ![-17, 6, 12, -6, 12, -6, -4, -1]),
   (1, ![-11, -6, 12, -6, 12, -6, -4, -1]),
   (2, ![1, -6, -12, 6, 12, -6, -4, -1]),
   (3, ![1, -6, -6, -6, 12, -6, -4, -1]),
   (4, ![13, -6, -6, -6, -12, 6, -4, -1]),
   (5, ![13, -6, -6, -6, -6, -6, 2, -1]),
   (6, ![13, -6, -6, -6, -6, -4, -2, 1]),
   (7, ![13, -6, -6, -6, -6, -4, -1, -1]),
   (0, ![-13, 7, 7, -6, 7, -4, -1, -1]),
   (1, ![-6, -7, 7, -6, 7, -4, -1, -1]),
   (2, ![1, -7, -7, 1, 7, -4, -1, -1]),
   (3, ![1, -7, -6, -1, 7, -4, -1, -1]),
   (4, ![8, -7, -6, -1, -7, 3, -1, -1]),
   (5, ![8, -7, -6, -1, -4, -3, 2, -1]),
   (6, ![8, -7, -6, -1, -4, -1, -2, 1]),
   (7, ![8, -7, -6, -1, -4, -1, -1, -1]),
   (0, ![-8, 1, 2, -1, 4, -1, -1, -1]),
   (1, ![-7, -1, 2, -1, 4, -1, -1, -1]),
   (2, ![-5, -1, -2, 1, 4, -1, -1, -1]),
   (3, ![-5, -1, -1, -1, 4, -1, -1, -1]),
   (4, ![-1, -1, -1, -1, -4, 3, -1, -1]),
   (5, ![-1, -1, -1, -1, -1, -3, 2, -1]),
   (6, ![-1, -1, -1, -1, -1, -1, -2, 1]),
   (7, ![-1, -1, -1, -1, -1, -1, -1, -1])]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 7000 in
theorem verifies : Flag.verified Cart (fun _ => 1) longest=true := by decide +kernel
theorem good_path : Flag.Path charge 120 where
  self i := by rw [cart_eq];exact (show ∀ j,Cart j j=2 by decide +kernel) i
  exists_list := by
    refine ⟨longest,by rfl,?_⟩
    have e : (fun i j => charge i (ECO.e j))=Cart := funext fun i => funext (cart_eq i)
    rw [e]
    exact Flag.checked _ _ _ verifies
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open ECO EIC
open scoped Classical
variable {a : Fin 120 → R}
theorem expan (v : R) : ∑ i,v i • ECO.e i=v := by
  funext j
  simp [Finset.sum_apply,ECO.e]
theorem norm (v : R) (hv : Rt v) : ∑ i,v i * ip v (ECO.e i)=2 := by
  have e (s : Finset (Fin 8)) :
      ∑ i ∈ s,v i * ip v (ECO.e i)=ip v (∑ i ∈ s,v i • ECO.e i) := by
    induction s using Finset.induction_on with
    | empty => simp [ip_zero_right]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ip_add_right,ip_smul_right,ih]
  rw [e,expan,ip_self hv]
theorem descend (ha : Good 5 a) (j : Fin 120)
    (hn : ∀ i : Fin 8,a j≠ECO.e i) :
    ∃ i b,a b=a j-ECO.e i ∧ ip (a j) (ECO.e i)=1 ∧ ECO.wt a b<ECO.wt a j := by
  have hv := rt_eight ha j
  have ex : ∃ i,0 < ip (a j) (ECO.e i) := by
    by_contra! h
    have q := Finset.sum_nonpos (s:=Finset.univ)
      (fun i _ => mul_nonpos_of_nonneg_of_nonpos (((mem_eight ha _).mp ⟨j,rfl⟩).1 i) (h i))
    rw [norm _ hv] at q
    omega
  obtain ⟨i,hi⟩ := ex
  have ep : ECO.ht (ECO.e i)=1 := Flag.start_val _
  have hp := ht_pos ha j
  have hu : Rt (ECO.e i) := rt_e i
  have hb := ip_bound hu hv (hn i) (by intro h;rw [h,ECO.ht_neg,ep] at hp;omega)
  rw [ip_comm] at hb
  have e : ip (a j) (ECO.e i)=1 := by omega
  have hr := (rt_sub_iff hv hu).mpr e
  have h : ECO.ht (a j-ECO.e i)=ECO.ht (a j)-1 := by
    rw [sub_eq_add_neg,ECO.ht_add,ECO.ht_neg,ep];ring
  rcases (isRoot_eight ha _).mpr hr with ⟨b,hb⟩|⟨b,hb⟩
  · exact ⟨i,b,hb,e,by unfold ECO.wt;rw [hb,h];omega⟩
  · have := ht_pos ha b
    rw [hb,ECO.ht_neg,h] at this
    omega
end LiuOpen.E8
end

section
namespace LiuOpen.Arc
def s0 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1)]
def s1 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![0,0,0,0,0,0,1,1],4)]
set_option maxHeartbeats 12000000 in
theorem block0 : grid s0 ∧ legal ![0,0,0,0,0,0,0,1] ∧ update s0 s1 ![0,0,0,0,0,0,0,1] 1 := by decide
def s2 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![0,0,0,0,0,1,1,0],4)]
set_option maxHeartbeats 12000000 in
theorem block1 : grid s1 ∧ legal ![0,0,0,0,0,0,1,0] ∧ update s1 s2 ![0,0,0,0,0,0,1,0] 1 := by decide
def s3 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![0,0,0,0,1,1,0,0],4)]
set_option maxHeartbeats 12000000 in
theorem block2 : grid s2 ∧ legal ![0,0,0,0,0,1,0,0] ∧ update s2 s3 ![0,0,0,0,0,1,0,0] 1 := by decide
def s4 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,0,0,1,0,0,0],4)]
set_option maxHeartbeats 12000000 in
theorem block3 : grid s3 ∧ legal ![0,0,0,0,1,0,0,0] ∧ update s3 s4 ![0,0,0,0,1,0,0,0] 1 := by decide
def s5 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![0,0,1,1,0,0,0,0],4),(![1,0,0,0,1,0,0,0],4)]
set_option maxHeartbeats 12000000 in
theorem block4 : grid s4 ∧ legal ![0,0,0,1,0,0,0,0] ∧ update s4 s5 ![0,0,0,1,0,0,0,0] 1 := by decide
def s6 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,0,0,1,0,0,0],4),(![1,0,1,0,0,0,0,0],4),(![1,0,1,0,1,0,0,0],1)]
set_option maxHeartbeats 12000000 in
theorem block5 : grid s5 ∧ legal ![0,0,1,0,0,0,0,0] ∧ update s5 s6 ![0,0,1,0,0,0,0,0] 1 := by decide
def s7 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,0,0,1,0,0,0],4),(![1,0,1,0,0,0,0,0],4),(![1,1,0,0,0,0,0,0],4),(![1,0,1,0,1,0,0,0],1),(![1,1,0,0,1,0,0,0],1),(![1,1,1,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],4)]
set_option maxHeartbeats 12000000 in
theorem block6 : grid s6 ∧ legal ![0,1,0,0,0,0,0,0] ∧ update s6 s7 ![0,1,0,0,0,0,0,0] 1 := by decide
def s8 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,1,0,1,0,0,0],1),(![1,1,0,0,1,0,0,0],1),(![1,1,1,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],4),(![2,1,1,0,1,0,0,0],1)]
set_option maxHeartbeats 12000000 in
theorem block7 : grid s7 ∧ legal ![1,0,0,0,0,0,0,0] ∧ update s7 s8 ![1,0,0,0,0,0,0,0] 1 := by decide
def s9 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![0,0,0,0,0,1,1,1],3),(![1,0,1,0,1,0,0,0],1),(![1,1,0,0,1,0,0,0],1),(![1,1,1,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],4),(![2,1,1,0,1,0,0,0],1)]
set_option maxHeartbeats 12000000 in
theorem block8 : grid s8 ∧ legal ![0,0,0,0,0,0,1,1] ∧ update s8 s9 ![0,0,0,0,0,0,1,1] 2 := by decide
def s10 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![0,0,0,0,1,1,1,0],3),(![1,0,1,0,1,0,0,0],1),(![1,1,0,0,1,0,0,0],1),(![1,1,1,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,1,0,0,1,1,1,0],3),(![2,1,1,0,1,0,0,0],1),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block9 : grid s9 ∧ legal ![0,0,0,0,0,1,1,0] ∧ update s9 s10 ![0,0,0,0,0,1,1,0] 2 := by decide
def s11 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,0,0,1,1,0,0],3),(![1,0,1,0,1,0,0,0],1),(![1,1,0,0,1,0,0,0],1),(![1,1,1,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![2,1,1,0,1,0,0,0],1),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block10 : grid s10 ∧ legal ![0,0,0,0,1,1,0,0] ∧ update s10 s11 ![0,0,0,0,1,1,0,0] 2 := by decide
def s12 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,0,0,1,1,0,0],3),(![1,0,1,0,1,0,0,0],1),(![1,0,1,1,0,0,0,0],3),(![1,1,0,0,1,0,0,0],1),(![1,1,1,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],1),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block11 : grid s11 ∧ legal ![0,0,1,1,0,0,0,0] ∧ update s11 s12 ![0,0,1,1,0,0,0,0] 2 := by decide
def s13 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,1,0,1,0,0,0],3),(![1,0,1,1,0,0,0,0],3),(![1,1,0,0,1,0,0,0],3),(![1,1,1,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],3),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block12 : grid s12 ∧ legal ![1,0,0,0,1,0,0,0] ∧ update s12 s13 ![1,0,0,0,1,0,0,0] 2 := by decide
def s14 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,1,0,0,1,0,0,0],3),(![1,1,1,0,0,0,0,0],3),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block13 : grid s13 ∧ legal ![1,0,1,0,0,0,0,0] ∧ update s13 s14 ![1,0,1,0,0,0,0,0] 2 := by decide
def s15 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block14 : grid s14 ∧ legal ![1,1,0,0,0,0,0,0] ∧ update s14 s15 ![1,1,0,0,0,0,0,0] 2 := by decide
def s16 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![0,0,0,0,1,1,1,1],2),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block15 : grid s15 ∧ legal ![0,0,0,0,0,1,1,1] ∧ update s15 s16 ![0,0,0,0,0,1,1,1] 3 := by decide
def s17 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,0,0,1,1,1,0],2),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block16 : grid s16 ∧ legal ![0,0,0,0,1,1,1,0] ∧ update s16 s17 ![0,0,0,0,1,1,1,0] 3 := by decide
def s18 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,1,0,1,1,0,0],3),(![1,1,0,0,1,1,0,0],3),(![1,1,1,0,1,0,0,0],4),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block17 : grid s17 ∧ legal ![1,0,0,0,1,1,0,0] ∧ update s17 s18 ![1,0,0,0,1,1,0,0] 3 := by decide
def s19 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,1,1,1,0,0,0],2),(![1,1,0,0,1,1,0,0],3),(![1,1,1,0,1,0,0,0],1),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block18 : grid s18 ∧ legal ![1,0,1,0,1,0,0,0] ∧ update s18 s19 ![1,0,1,0,1,0,0,0] 2 := by decide
def s20 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,1,0,0,1,1,0,0],3),(![1,1,1,0,1,0,0,0],1),(![1,1,1,1,0,0,0,0],3),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block19 : grid s19 ∧ legal ![1,0,1,1,0,0,0,0] ∧ update s19 s20 ![1,0,1,1,0,0,0,0] 3 := by decide
def s21 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,1,1,0,1,0,0,0],3),(![1,1,1,1,0,0,0,0],3),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block20 : grid s20 ∧ legal ![1,1,0,0,1,0,0,0] ∧ update s20 s21 ![1,1,0,0,1,0,0,0] 2 := by decide
def s22 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block21 : grid s21 ∧ legal ![1,1,1,0,0,0,0,0] ∧ update s21 s22 ![1,1,1,0,0,0,0,0] 2 := by decide
def s23 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,0,0,1,1,1,1],1),(![1,0,1,0,1,1,1,0],3),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],3),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block22 : grid s22 ∧ legal ![0,0,0,0,1,1,1,1] ∧ update s22 s23 ![0,0,0,0,1,1,1,1] 4 := by decide
def s24 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,1,0,1,1,1,0],2),(![1,0,1,1,1,1,0,0],4),(![1,1,0,0,1,1,1,0],2),(![1,1,1,0,1,1,0,0],3),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block23 : grid s23 ∧ legal ![1,0,0,0,1,1,1,0] ∧ update s23 s24 ![1,0,0,0,1,1,1,0] 4 := by decide
def s25 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,0,1,1,1,1,0,0],2),(![1,1,0,0,1,1,1,0],2),(![1,1,1,0,1,1,0,0],1),(![1,1,1,1,1,0,0,0],3),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block24 : grid s24 ∧ legal ![1,0,1,0,1,1,0,0] ∧ update s24 s25 ![1,0,1,0,1,1,0,0] 3 := by decide
def s26 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,1,0,0,1,1,1,0],2),(![1,1,1,0,1,1,0,0],1),(![1,1,1,1,1,0,0,0],1),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block25 : grid s25 ∧ legal ![1,0,1,1,1,0,0,0] ∧ update s25 s26 ![1,0,1,1,1,0,0,0] 3 := by decide
def s27 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,1,1,0,1,1,0,0],4),(![1,1,1,1,1,0,0,0],1),(![2,1,1,0,1,0,0,0],4),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block26 : grid s26 ∧ legal ![1,1,0,0,1,1,0,0] ∧ update s26 s27 ![1,1,0,0,1,1,0,0] 3 := by decide
def s28 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,1,1,1,1,0,0,0],2),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block27 : grid s27 ∧ legal ![1,1,1,0,1,0,0,0] ∧ update s27 s28 ![1,1,1,0,1,0,0,0] 1 := by decide
def s29 : Table := [(![0,0,0,0,0,0,0,1],1),(![0,0,0,0,0,0,1,0],1),(![0,0,0,0,0,1,0,0],1),(![0,0,0,0,1,0,0,0],1),(![0,0,0,1,0,0,0,0],1),(![0,0,1,0,0,0,0,0],1),(![0,1,0,0,0,0,0,0],1),(![1,0,0,0,0,0,0,0],1),(![1,1,1,0,1,1,1,0],2)]
set_option maxHeartbeats 12000000 in
theorem block28 : grid s28 ∧ legal ![1,1,1,1,0,0,0,0] ∧ update s28 s29 ![1,1,1,1,0,0,0,0] 3 := by decide
end LiuOpen.Arc
end

section
namespace LiuOpen.Arc
open ECO
variable {a : Fin 120 → R} {k : Type} [Field k] [CharP k 5]
def seed (a : Fin 120 → R) (k : Type) [Field k] (i : Fin 120) : k :=
  if ht (a i)=1 then 1 else 0
def obstruction : R := ![1,1,1,0,1,1,1,0]
theorem firstTable : ∀ v ∈ roots,read s0 v = if ht v=1 then 1 else 0 := by decide
theorem lastTable : ∀ v ∈ roots,read s29 v =
    (if ht v=1 then 1 else 0) + (if v=obstruction then 2 else 0) := by decide
theorem start (ha : Good 5 a) : reach a k s0 := by
  refine ⟨seed a k,?_,?_⟩
  · intro i h
    rw [firstTable _ (small_mem (mem_eBlock_wt ha i) (wt_pos ha i) h)]
    simp [seed,apply_ite (Int.cast : ℤ → k)]
  · intro z
    refine ⟨[],by simp,?_⟩
    funext j
    simp [action,Matrix.one_apply]
    rcases j with j|⟨_|_,i⟩
    · simp [extend,xi,root_cart,ht_zero]
    · have := ht_pos ha i
      simp [extend,xi,root_neg,ht_neg,show -ht (a i) ≠ 1 by omega]
    · by_cases h : ht (a i)=1
      · simp [extend,xi,root_pos,scaling,seed,h,wt]
      · simp [extend,xi,root_pos,scaling,seed,h]
theorem allSteps (ha : Good 5 a) : reach a k s29 := by
  have a0 : reach a k s0 := start ha
  have a1 := next ha a0 block0
  have a2 := next ha a1 block1
  have a3 := next ha a2 block2
  have a4 := next ha a3 block3
  have a5 := next ha a4 block4
  have a6 := next ha a5 block5
  have a7 := next ha a6 block6
  have a8 := next ha a7 block7
  have a9 := next ha a8 block8
  have a10 := next ha a9 block9
  have a11 := next ha a10 block10
  have a12 := next ha a11 block11
  have a13 := next ha a12 block12
  have a14 := next ha a13 block13
  have a15 := next ha a14 block14
  have a16 := next ha a15 block15
  have a17 := next ha a16 block16
  have a18 := next ha a17 block17
  have a19 := next ha a18 block18
  have a20 := next ha a19 block19
  have a21 := next ha a20 block20
  have a22 := next ha a21 block21
  have a23 := next ha a22 block22
  have a24 := next ha a23 block23
  have a25 := next ha a24 block24
  have a26 := next ha a25 block25
  have a27 := next ha a26 block26
  have a28 := next ha a27 block27
  have a29 := next ha a28 block28
  exact a29
theorem arc (ha : Good 5 a) (z : k) :
    ∃ g : List (token 120 k), (∀ u ∈ g,u.1=false) ∧
      ∀ i,wt a i ≤ 6 → action (step a 5) (xi a k) g (pos 8 i) =
        seed a k i + (if a i=obstruction then 2*z^5 else 0) := by
  obtain ⟨x,hx,hg⟩ := allSteps (k:=k) ha
  obtain ⟨g,hn,he⟩ := hg z
  refine ⟨g,hn,?_⟩
  intro i hi
  rw [he]
  change x i * z^(wt a i-1)=_
  rw [hx i hi,lastTable _ (small_mem (mem_eBlock_wt ha i) (wt_pos ha i) hi)]
  by_cases h : a i=obstruction
  · have hd : ht obstruction=6 := by decide
    simp [seed,wt,h,hd]
  · by_cases hm : ht (a i)=1
    · simp [h,hm,seed,wt]
    · simp [h,hm,seed]
end LiuOpen.Arc
end

section
namespace LiuOpen.Negative
open ECO
open scoped Classical Matrix
variable {a : Fin 120 → Vec 8} {k : Type} [Field k] [CharP k 5]
noncomputable def badIndex (a : Fin 120 → Vec 8) := idx a (ekRoots 3)
theorem badValue (ha : Good 5 a) : ek a k (badIndex a)=1 := by
  rw [ek,Finset.sum_eq_single_of_mem 3 (Finset.mem_univ _)]
  · simp [badIndex,ekVals]
  · intro j _ hj
    apply ite_eq_right
    intro he
    have H := congrArg a he
    rw [badIndex,ekRoots_idx ha,ekRoots_idx ha] at H
    have hne : ∀ j : Fin 7,j ≠ 3 → ekRoots 3 ≠ ekRoots j := by decide
    exact hne j hj H
theorem nullEk (ha : Good 5 a) (j : Slot 8 120) :
    (∑ i,ECO.tangent a k 5 i j * ek a k i)=0 := by
  have e := congrFun (ek_xi ha k) j
  have h5 : (5:k)=0 := by simpa using CharP.cast_eq_zero k 5
  rw [h5,zero_smul,combo,Matrix.vecMul_sum] at e
  simp only [Finset.sum_apply,Matrix.vecMul_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
  simpa only [mul_comm (ek a k _)] using (show
    (∑ i,ek a k i * ECO.tangent a k 5 i j)=0 from e)
theorem linear_full (ha : Good 5 a) (x : Fin 120 → k)
    (h : ∀ j,(∑ i,ECO.tangent a k 5 i j * x i)=0) (hb : x (badIndex a)=0) : x=0 := by
  let y := x - x (eq8 a) • ek a k
  have hy : y=0 := by
    apply rank8 ha k
    · change x (eq8 a)-x (eq8 a)*ek a k (eq8 a)=0
      rw [ek_q ha,mul_one,sub_self]
    · intro j
      simp only [y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
        mul_left_comm _ (x (eq8 a)),Finset.sum_sub_distrib,←Finset.mul_sum,h,nullEk ha,
        mul_zero,sub_zero]
  have hz : x (eq8 a)=0 := by
    have h0 := congrFun hy (badIndex a)
    simpa [y,hb,badValue ha] using h0
  simpa [y,hz] using hy
end LiuOpen.Negative
end

section
namespace LiuOpen.Negative
open ECO Matrix
open scoped Classical
variable {k : Type} [Field k] {I J : Type} [Fintype I] [Fintype J]
theorem transpose_surj (A : Matrix I J k)
    (h : ∀ x : I → k,(∀ j,(∑ i,A i j * x i)=0) → x=0) (y : I → k) :
    ∃ b : J → k,∀ i,(∑ j,A i j * b j)=y i := by
  let L := Matrix.toLin' A
  have hL : LinearMap.range L=⊤ := by
    by_contra hn
    obtain ⟨f,hf,he⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    let x := fun i => f (Pi.single i 1)
    have law (z : I → k) : f z=∑ i,z i*x i := by
      have e : z=∑ i,z i • Pi.single i (1:k) := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      nth_rw 1 [e]
      simp [x]
    have hx : x=0 := by
      apply h
      intro j
      have hz : L (Pi.single j 1) ∈ LinearMap.ker f := he ⟨_,rfl⟩
      rw [LinearMap.mem_ker,law] at hz
      simpa [L,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Pi.single_apply] using hz
    apply hf
    ext z
    simp [law,hx]
  obtain ⟨b,hb⟩ := LinearMap.range_eq_top.mp hL y
  exact ⟨b,fun i => congrFun hb i⟩
variable {a : Fin 120 → Vec 8} [CharP k 5]
theorem cover (ha : Good 5 a) (y : Fin 120 → k) :
    ∃ b : Slot 8 120 → k,∃ c : k,∀ i,
      (if i=badIndex a then c else 0) + ∑ j,ECO.tangent a k 5 i j*b j=y i := by
  let A := Matrix.of fun i : Fin 120 => fun j : Option (Slot 8 120) =>
    Option.elim j (if i=badIndex a then (1:k) else 0) (ECO.tangent a k 5 i)
  have h (x : Fin 120 → k) (hx : ∀ j,(∑ i,A i j*x i)=0) : x=0 := by
    apply linear_full ha _ (fun j => hx (some j))
    simpa [A] using hx none
  obtain ⟨b,hb⟩ := transpose_surj A h y
  refine ⟨b ∘ some,b none,?_⟩
  intro i
  simpa [A,Fintype.sum_option] using hb i
end LiuOpen.Negative
end

section
namespace LiuOpen.Negative
open ECO
open scoped Classical
variable {a : Fin 120 → Vec 8} {k : Type} [Field k]
def mono (a : Fin 120 → Vec 8) (x : Fin 120 → k) :=
  ∀ j,wt a j=1 → x j=1
theorem delta (ha : Good 5 a) {x : Fin 120 → k} (hx : mono a x)
    (i j : Fin 120) (hj : wt a j ≤ wt a i+1) (t : k) :
    move a x (a i) (-t) j=x j + ECO.tangent a k 5 j (.inr (false,i))*t := by
  rw [move,e8_tangent_neg _ ha]
  have hh : ht (a j-a i) ≤ 1 := by
    rw [sub_eq_add_neg,ht_add,ht_neg,ht_wt ha,ht_wt ha];omega
  by_cases hm : a j-a i ∈ Set.range a
  · obtain ⟨l,hl⟩ := hm
    rw [←hl] at hh
    have h₁ : ht (a l)=1 := by have := ht_pos ha l; omega
    have he : ∃ q : Fin 8,a j-a i=e q := by
      rw [←hl]
      exact (ht_one_iff ha (j:=.inr (true,l))).mp h₁
    have hs := EIC.sign_swap k (rt_eight ha j) (EIC.rt_neg (rt_eight ha i))
      (by rw [←sub_eq_add_neg,←hl];exact rt_eight ha l)
    rw [EIC.sign_neg_left,EIC.sign_neg_right] at hs
    rw [←hl] at he
    simp only [he,ite_true,←hl,get,Set.mem_range_self,idx_a ha,hx l (by rw [wt,h₁];rfl),hs]
    ring
  · have he : ¬∃ q : Fin 8,a j-a i=e q := by
      rintro ⟨q,h⟩
      exact hm (h.symm ▸ simple_mem ha q)
    simp [get,he,hm]
theorem early (ha : Good 5 a) (x : Fin 120 → k) (i j : Fin 120) (hj : wt a j ≤ wt a i) (t : k) :
    move a x (a i) t j = x j := by
  have he : a j-a i ∉ Set.range a := by
    rintro ⟨l,hl⟩
    have e := congrArg ht (eq_sub_iff_add_eq.mp hl)
    rw [ht_add,ht_wt ha,ht_wt ha,ht_wt ha] at e
    have := wt_pos ha l
    omega
  simp [move,get,he]
theorem stable (ha : Good 5 a) {x : Fin 120 → k} (hx : mono a x)
    (i : Fin 120) (t : k) : mono a (move a x (a i) t) := by
  intro j hj
  rw [early ha _ _ _ (by have := wt_pos ha i; omega),hx j hj]
end LiuOpen.Negative
end

section
namespace LiuOpen.Negative
open ECO
open scoped Classical
variable {a : Fin 120 → Vec 8} {k : Type} [Field k]
def down (g : List (token 120 k)) := ∀ u ∈ g,u.1=false
def reached (a : Fin 120 → Vec 8) (x : Fin 120 → k) :=
  ∃ g : List (token 120 k),down g ∧ action (step a 5) (xi a k) g = extend 8 x
theorem base (ha : Good 5 a) : reached a (Arc.seed a k) := by
  refine ⟨[],by intro u h;contradiction,?_⟩
  funext j
  simp [action,Matrix.one_apply]
  rcases j with _|⟨_|_,i⟩
  · simp [extend,xi,root_cart,ht_zero]
  · have := ht_pos ha i
    simp [extend,xi,root_neg,ht_neg,show -ht (a i) ≠ 1 by omega]
  · rfl
theorem advance (ha : Good 5 a) {x : Fin 120 → k} (hx : reached a x) (i : Fin 120) (t : k) :
    reached a (move a x (a i) t) := by
  obtain ⟨g,hg,he⟩ := hx
  refine ⟨g++[(false,i,t)],?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (hg u) (fun h => by rw [List.mem_singleton.mp h])
  · rw [action_append,he,oneMove ha]
theorem truncGet (ha : Good 5 a) {x y : Fin 120 → k} (eq : ∀ j,wt a j<6 → x j=y j)
    (i j : Fin 120) (hj : wt a j ≤ 6) : get a x (a j-a i)=get a y (a j-a i) := by
  unfold get
  split
  · rename_i h
    obtain ⟨l,hl⟩ := h
    have e := congrArg ht (eq_sub_iff_add_eq.mp hl)
    rw [ht_add,ht_wt ha,ht_wt ha,ht_wt ha] at e
    have := wt_pos ha i
    rw [←hl,idx_a ha,eq l (by omega)]
  · rfl
theorem truncateAct (ha : Good 5 a) {x y : Fin 120 → k} (eq : ∀ j,wt a j<6 → x j=y j)
    {g : List (token 120 k)} (hg : down g) :
    ∃ z : Fin 120 → k,action (step a 5) (extend 8 x) g=extend 8 z ∧
      ∀ j,wt a j ≤ 6 → z j = action (step a 5) (extend 8 y) g (pos 8 j) + (x j-y j) := by
  induction g generalizing x y with
  | nil =>
    refine ⟨x,?_,?_⟩
    · funext j; simp [action,Matrix.one_apply]
    · intro j _
      simp [action,Matrix.one_apply,pos,extend]
  | cons u g ih =>
    obtain ⟨b,i,t⟩ := u
    have hb : b=false := hg _ (List.mem_cons_self ..)
    subst b
    have hm : ∀ j,wt a j<6 → move a x (a i) t j=move a y (a i) t j := by
      intro j hj
      rw [move,move,truncGet ha eq i j hj.le,eq j hj]
    obtain ⟨z,he,hz⟩ := ih hm (fun u h => hg u (List.mem_cons_of_mem _ h))
    have law (v : Fin 120 → k) :
        action (step a 5) (extend 8 v) ((false,i,t)::g) =
        action (step a 5) (extend 8 (move a v (a i) t)) g := by
      rw [←oneMove ha,←action_append,List.singleton_append]
    refine ⟨z,(law x).trans he,?_⟩
    intro j hj
    rw [law,hz j hj,move,move,truncGet ha eq _ _ hj,add_sub_add_right_eq_sub]
theorem arc_apply [CharP k 5] [IsAlgClosed k] (ha : Good 5 a)
    {x : Fin 120 → k} (hx : reached a x) (c : k) :
    ∃ y,reached a y ∧ ∀ i,wt a i ≤ 6 → y i=x i+if i=badIndex a then c else 0 := by
  have h2 : (2:k) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff k 5]
    decide
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c/2) (by decide : 0<5)
  have hc : 2*z^5=c := by rw [mul_comm,hz,div_mul_cancel₀ _ h2]
  obtain ⟨g,hg,he⟩ := hx
  obtain ⟨w,hw,hwact⟩ := Arc.arc ha z
  have hs : extend 8 (Arc.seed a k) = xi a k := by
    funext j
    rcases j with _|⟨_|_,i⟩
    · simp [extend,xi,root_cart,ht_zero]
    · have := ht_pos ha i
      simp [extend,xi,root_neg,ht_neg,show -ht (a i) ≠ 1 by omega]
    · rfl
  obtain ⟨b,hb,_⟩ := truncateAct ha (x:=Arc.seed a k) (y:=Arc.seed a k)
    (fun _ _ => rfl) (g:=w) hw
  rw [hs] at hb
  have hbad : a (badIndex a)=Arc.obstruction := ekRoots_idx ha 3
  have law (i) (hi : wt a i≤6) : b i=Arc.seed a k i+if i=badIndex a then c else 0 := by
    have hh := hwact i hi
    simp only [hb,←hbad,hc,ha.1.eq_iff] at hh
    exact hh
  have hh (i) (hi : wt a i < 6) : b i=Arc.seed a k i := by
    have hn : i≠badIndex a := by
      rintro rfl
      have H : wt a (badIndex a)=6 := ekRoots_wt ha 3
      omega
    rw [law i hi.le,ite_eq_right hn,add_zero]
  obtain ⟨y,hy,heq⟩ := truncateAct ha hh hg
  refine ⟨y,⟨w++g,fun u hu => (List.mem_append.mp hu).elim (hw u) (hg u),?_⟩,?_⟩
  · rw [action_append,hb,hy]
  · intro i hi
    rw [heq i hi,hs,he,law i hi,add_sub_cancel_left]
    rfl
end LiuOpen.Negative
end

section
namespace LiuOpen.Negative
open ECO
open scoped Classical
variable {a : Fin 120 → Vec 8} {k : Type} [Field k]
def group (a : Fin 120 → Vec 8) (d : ℕ) := Finset.univ.filter (fun i => wt a i=d)
theorem batch (ha : Good 5 a) {x : Fin 120 → k} (hx : reached a x) (hm : mono a x)
    (b : Fin 120 → k) (d : ℕ) (s : Finset (Fin 120)) (hs : ∀ i ∈ s,wt a i=d) :
    ∃ y,reached a y ∧ mono a y ∧ (∀ j,wt a j ≤ d → y j=x j) ∧
      ∀ j,wt a j=d+1 → y j=x j + ∑ i ∈ s,ECO.tangent a k 5 j (.inr (false,i))*b i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,hm,fun _ _ => rfl,fun _ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,hy',hl,hd⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have h := hs i (Finset.mem_insert_self ..)
    refine ⟨_,advance ha hy i (-b i),stable ha hy' _ _,?_,?_⟩
    · intro j hj
      rw [early ha _ _ _ (by omega),hl j hj]
    · intro j hj
      rw [delta ha hy' _ _ (by omega),hd j hj,Finset.sum_insert hi]
      abel
theorem support (ha : Good 5 a) (j i : Fin 120) (d : ℕ) (hj : wt a j=d+1)
    (hi : wt a i≠d) : ECO.tangent a k 5 j (.inr (false,i))=0 := by
  apply tangent_support ha
  rw [ow,root_neg,ht_neg,ht_wt ha]
  omega
theorem equation (ha : Good 5 a) (j : Fin 120) (d : ℕ) (hd : 0<d) (hj : wt a j=d+1)
    (b : Slot 8 120 → k) : (∑ l,ECO.tangent a k 5 j l*b l) =
    ∑ i ∈ group a d,ECO.tangent a k 5 j (.inr (false,i))*b (.inr (false,i)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h1 : ht (a j) ≠ 1 := by rw [ht_wt ha];omega
  simp only [e8_tangent_cart _ ha,ite_eq_right h1,zero_mul,Finset.sum_const_zero,zero_add,
    Fintype.sum_bool,e8_tangent_pos _ ha]
  rw [group,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : wt a i=d
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi,support ha j i d hj hi,zero_mul]
variable [CharP k 5] [IsAlgClosed k]
theorem correction (ha : Good 5 a) {x : Fin 120 → k} (hx : reached a x) (d : ℕ) (c : k) :
    ∃ y,reached a y ∧ (∀ j,wt a j≤d → y j=x j) ∧
       ∀ j,wt a j=d+1 → y j=x j+if j=badIndex a then c else 0 := by
  have hb : wt a (badIndex a)=6 := ekRoots_wt ha 3
  by_cases hd : d=5
  · subst d
    obtain ⟨y,hy,h⟩ := arc_apply ha hx c
    refine ⟨y,hy,?_,fun j hj => h j hj.le⟩
    intro j hj
    have hn : j≠badIndex a := by rintro rfl;omega
    rw [h j (by omega),ite_eq_right hn,add_zero]
  · refine ⟨x,hx,fun _ _ => rfl,?_⟩
    intro j hj
    have hn : j≠badIndex a := by rintro rfl;omega
    rw [ite_eq_right hn,add_zero]
theorem layers (ha : Good 5 a) (y : Fin 120 → k) (hm : mono a y) (d : ℕ) :
    ∃ x,reached a x ∧ ∀ j,wt a j ≤ d+1 → x j=y j := by
  induction d with
  | zero =>
    refine ⟨_,base (k:=k) ha,?_⟩
    intro j hj
    have e : wt a j=1 := by have := wt_pos ha j;omega
    simp [hm j e,Arc.seed,ht_wt ha,e]
  | succ d ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨b,c,hb⟩ := cover ha (y-x)
    obtain ⟨v,hv,hvl,hvd⟩ := correction ha hx (d+1) c
    have hvm : mono a v := by
      intro j hj
      rw [hvl j (by omega),he j (by omega),hm j hj]
    obtain ⟨z,hz,_,hzl,hzd⟩ := batch ha hv hvm (fun i => b (.inr (false,i)))
      (d+1) (group a (d+1)) (fun i hi => (Finset.mem_filter.mp hi).2)
    refine ⟨z,hz,?_⟩
    intro j hj
    rcases lt_or_eq_of_le hj with h|h
    · rw [hzl j (by omega),hvl j (by omega),he j (by omega)]
    · rw [hzd j h,hvd j h,add_assoc,←equation ha j (d+1) (by omega) h b,
        hb j,Pi.sub_apply,add_sub_cancel]
theorem negative (ha : Good 5 a) (y : Fin 120 → k) (hm : mono a y) : reached a y := by
  obtain ⟨x,hx,e⟩ := layers ha y hm 29
  have h : x=y := funext fun i => e i (e_wt_lt ha i).le
  exact h ▸ hx
end LiuOpen.Negative
end

section
namespace LiuOpen.E8
open ECO
variable {k : Type} [Field k] {a : Fin 120 → R}
theorem scales (ha : Good 5 a) : prescribe a 5 k := by
  apply prescribe_of (fun v i => EIC.ip v (e i)) inverse check_inverse
  intro i d
  change words a 5 (tor a (e i) (d:k))
  rw [←tor_eq ha i d.ne_zero]
  have hw (x : k) : words a 5 (W a (e i) x) :=
    words_mul (words_mul (words_simple ha i x).1 (words_simple ha i x⁻¹).2) (words_simple ha i x).1
  exact words_mul (hw _) (hw _)
theorem all_simple [IsAlgClosed k] [CharP k 5] (ha : Good 5 a)
    (y : Fin 120 → k) (hy : ∀ j,wt a j=1 → y j≠0) :
    extend 8 y ∈ Set.range (action (step a 5) (xi a k)) := by
  refine nonzero_simple ha (scales ha) ?_ y hy
  intro x hx
  obtain ⟨g,_,h⟩ := Negative.negative ha x hx
  exact ⟨g,h⟩
end LiuOpen.E8
end

section
namespace LiuOpen.E8
open Matrix ECO EIC LiuOpen.Flag
open scoped Classical
variable {k : Type} [Field k] [CharP k 5] {a : Fin 120 → R}
theorem pull (ha : Good 5 a) (i : Fin 8) {u v : R} (hu : Rt u) (hv : Rt v)
    (he : EIC.refl (ECO.e i) u=v) (h : ∀ s : k,Simple a 5 (mat a 5 v s)) (t : k) :
    Simple a 5 (mat a 5 u t) := by
  obtain ⟨c,hc,hw⟩ := reflect (k:=k) ha i hu
  rw [he] at hw
  have e := conj ha (W_auto ha i 1) hu hv hw t
  have eq := congrArg (fun m => rep a 5 i (-1:k)*m) e
  have f : rep a 5 i (-1:k)*rep a 5 i (1:k)=1 := (rank (laws ha) i).iw
  rw [←mul_assoc,f,one_mul] at eq
  rw [eq]
  exact .mul (simple_rep _ _ _ _) (.mul (h _) (simple_rep _ _ _ _))
theorem generated (ha : Good 5 a) : generates a 5 k := by
  have h (j : Fin 120) : (∀ t : k,Simple a 5 (mat a 5 (a j) t)) ∧
      (∀ t : k,Simple a 5 (mat a 5 (-a j) t)) := by
    induction j using (measure (ECO.wt a)).wf.induction with
    | h j ih =>
      by_cases e : ∃ i,a j=ECO.e i
      · obtain ⟨i,he⟩ := e
        rw [he]
        exact ⟨fun t => .pos i t,fun t => .neg i t⟩
      push Not at e
      obtain ⟨i,b,hb,he,hlt⟩ := descend ha j e
      obtain ⟨h₁,h₂⟩ := ih b hlt
      have hx : EIC.refl (ECO.e i) (a j)=a b := by
        rw [EIC.refl,ip_comm,he,one_smul,hb]
      have hy : EIC.refl (ECO.e i) (-a j)= -a b := by
        rw [←hx,EIC.refl,EIC.refl,ip_neg_right,neg_smul];abel
      exact ⟨pull ha i (rt_eight ha j) (rt_eight ha b) hx h₁,
        pull ha i (rt_neg (rt_eight ha j)) (rt_neg (rt_eight ha b)) hy h₂⟩
  rintro ⟨_|_,j,t⟩
  · exact (h j).2 t
  · exact (h j).1 t
theorem closed_cone [IsAlgClosed k] (ha : Good 5 a) :
    cl (nil a 5 k)=nil a 5 k ∧
    param (Set.range (action (LiuOpen.step a 5) (xi a k))) (nil a 5 k) (2*120) :=
  incidence ha (laws ha) (tracking ha) good_path (generated ha) (all_simple ha)
end LiuOpen.E8
end

section
namespace LiuOpen.G2
open ECO
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
theorem both (u v : Vec 2) : B 2 (-u) v = B 2 u (-v) := by
  rw [g_B,g_B]
  simp
theorem flips (a : Fin 6 → Vec 2) (x : Vec 2) : isRoot a (-x) ↔ isRoot a x := by
  simp [isRoot,or_comm]
theorem entry (ha : Good 2 a) (i l j : Fin 6) (t : k) :
    mat a 2 (-a i) t (pos 2 l) (pos 2 j) =
      ECO.step a 2 i t (.inr (false,l)) (.inr (false,j)) := by
  have he : (Finset.range 3).filter (fun m => isRoot a (a j - (m+1) • -a i)) =
      (Finset.range 3).filter (fun m => isRoot a (-a j - (m+1) • a i)) := by
    ext m
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    rw [←flips a (-a j - (m+1) • a i)]
    rw [show -(-a j - (m+1) • a i)=a j - (m+1) • -a i by rw [smul_neg];abel]
  have E (d : ℕ) : a l=a j+d • -a i ↔ -a l= -a j+d • a i := by
    rw [←neg_inj (a:=a l),neg_add,smul_neg,neg_neg]
  have H : a l = -a i ↔ -a l = a i := by rw [neg_eq_iff_eq_neg]
  simp only [mat,ECO.step,pos,Matrix.of_apply,root_pos,root_neg,both,
    Sum.inr.injEq,Prod.mk.injEq,true_and,neg_neg,neg_inj,E,H]
  erw [he]
  rfl
theorem shifted (ha : Good 2 a) (i l j : Fin 6) (t : k) :
    mat a 2 (-a (gEquiv ha i)) t (pos 2 (gEquiv ha l)) (pos 2 (gEquiv ha j)) =
    ECO.step gList 2 i t (.inr (false,l)) (.inr (false,j)) := by
  rw [entry ha]
  exact g_step ha i t (.inr (false,l)) (.inr (false,j))
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO
open scoped Classical
def rev : GIdx ≃ GIdx :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (⟨Bool.not,Bool.not,by intro x;cases x <;> rfl,by intro x;cases x <;> rfl⟩ : Bool ≃ Bool) (Equiv.refl _))
theorem rev_root (a : Fin 6 → Vec 2) (j : GIdx) : root a (rev j) = -root a j := by
  rcases j with q|⟨_|_,i⟩
  · change (0:Vec 2)= -0; simp
  · change a i = - -a i; simp
  · rfl
theorem cart_neg : ∀ i q : Fin 2,
    (B 2 (-e i) (e q) + B 2 (e q) (-e i))/len 2 q =
      -((B 2 (e i) (e q) + B 2 (e q) (e i))/len 2 q) := by
  intro i q
  fin_cases i <;> fin_cases q <;> norm_num [g_B,e,len]
theorem opp_neg : ∀ i q : Fin 2,
    (-e i) q *len 2 q/B 2 (-e i) (-e i) =
      -((e i) q *len 2 q/B 2 (e i) (e i)) := by
  intro i q
  fin_cases i <;> fin_cases q <;> norm_num [g_B,e,len]
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
theorem reversed (a : Fin 6 → Vec 2) (i : Fin 2) (t : k) (l j : GIdx) :
    mat a 2 (-e i) t l j=mat a 2 (e i) t (rev l) (rev j) := by
  have he : (Finset.range 3).filter (fun m => isRoot a (root a j - (m+1) • -e i)) =
      (Finset.range 3).filter (fun m => isRoot a (-root a j - (m+1) • e i)) := by
    ext m
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    rw [←flips a (-root a j - (m+1) • e i)]
    rw [show -(-root a j - (m+1) • e i)=root a j - (m+1) • -e i by rw [smul_neg];abel]
  have E (d : ℕ) : root a l=root a j+d • -e i ↔ -root a l= -root a j+d • e i := by
    rw [←neg_inj (a:=root a l),neg_add,smul_neg,neg_neg]
  have H : root a l = -e i ↔ -root a l = e i := by rw [neg_eq_iff_eq_neg]
  simp only [mat,Matrix.of_apply,Equiv.apply_eq_iff_eq,rev_root,CharTwo.neg_eq,ite_self,neg_neg,neg_inj,E,H]
  rcases j with q|⟨s,b⟩
  · simp only [show rev (.inl q)=.inl q from rfl,cart_neg,Int.cast_neg,CharTwo.neg_eq]
  · erw [he]
    rcases l with q|⟨r,c⟩
    · simp only [show rev (.inl q)=.inl q from rfl,show rev (.inr (s,b))=.inr (!s,b) from rfl,
        opp_neg,Int.cast_neg,CharTwo.neg_eq]
    · rfl
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO
open scoped Classical
theorem all_cart_neg : ∀ (i : Fin 6) (q : Fin 2),
    (B 2 (-gList i) (e q) + B 2 (e q) (-gList i))/len 2 q =
      -((B 2 (gList i) (e q) + B 2 (e q) (gList i))/len 2 q) := by
  intro i q
  fin_cases i <;> fin_cases q <;> norm_num [g_B,e,len,gList]
theorem all_opp_neg : ∀ (i : Fin 6) (q : Fin 2),
    (-gList i) q *len 2 q/B 2 (-gList i) (-gList i) =
      -((gList i) q *len 2 q/B 2 (gList i) (gList i)) := by
  intro i q
  fin_cases i <;> fin_cases q <;> norm_num [g_B,e,len,gList]
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
theorem all_reversed (a : Fin 6 → Vec 2) (i : Fin 6) (t : k) (l j : GIdx) :
    mat a 2 (-gList i) t l j=mat a 2 (gList i) t (rev l) (rev j) := by
  have he : (Finset.range 3).filter (fun m => isRoot a (root a j - (m+1) • -gList i)) =
      (Finset.range 3).filter (fun m => isRoot a (-root a j - (m+1) • gList i)) := by
    ext m
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    rw [←flips a (-root a j - (m+1) • gList i)]
    rw [show -(-root a j - (m+1) • gList i)=root a j - (m+1) • -gList i by rw [smul_neg];abel]
  have E (d : ℕ) : root a l=root a j+d • -gList i ↔ -root a l= -root a j+d • gList i := by
    rw [←neg_inj (a:=root a l),neg_add,smul_neg,neg_neg]
  have H : root a l = -gList i ↔ -root a l = gList i := by rw [neg_eq_iff_eq_neg]
  simp only [mat,Matrix.of_apply,Equiv.apply_eq_iff_eq,rev_root,CharTwo.neg_eq,ite_self,neg_neg,neg_inj,E,H]
  rcases j with q|⟨s,b⟩
  · simp only [show rev (.inl q)=.inl q from rfl,all_cart_neg,Int.cast_neg,CharTwo.neg_eq]
  · erw [he]
    rcases l with q|⟨r,c⟩
    · simp only [show rev (.inl q)=.inl q from rfl,show rev (.inr (s,b))=.inr (!s,b) from rfl,
        all_opp_neg,Int.cast_neg,CharTwo.neg_eq]
    · rfl
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
def idx (i : Fin 2) : Fin 6 := ⟨i.val,by omega⟩
theorem simple_root (i : Fin 2) : gList (idx i) = e i := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl
theorem pos_mat (ha : Good 2 a) (i : Fin 2) (t : k) (l j : GIdx) :
    mat a 2 (e i) t (gSlot ha l) (gSlot ha j) = ECO.step gList 2 (idx i) t l j := by
  rw [←g_step ha,←simple_root,←gEquiv_eq ha]
  rfl
theorem comm (ha : Good 2 a) (j : GIdx) : rev (gSlot ha j) = gSlot ha (rev j) := by
  cases j <;> rfl
theorem neg_mat (ha : Good 2 a) (i : Fin 2) (t : k) (l j : GIdx) :
    mat a 2 (-e i) t (gSlot ha l) (gSlot ha j) = ECO.step gList 2 (idx i) t (rev l) (rev j) := by
  rw [reversed,comm ha,comm ha,pos_mat ha]
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
def implement (ha : Good 2 a) (F : (GIdx → k) → GIdx → k) :=
  ∃ M, words a 2 M ∧ ∀ x : GIdx → k,(M.mulVec x) ∘ gSlot ha = F (x ∘ gSlot ha)
theorem combine (ha : Good 2 a) {F G : (GIdx → k) → GIdx → k}
    (hf : implement ha F) (hg : implement ha G) : implement ha (F ∘ G) := by
  obtain ⟨M,hM,e⟩ := hf
  obtain ⟨N,hN,f⟩ := hg
  refine ⟨M*N,words_mul hM hN,fun x => ?_⟩
  rw [←mulVec_mulVec,e,f];rfl
theorem plus (ha : Good 2 a) (i : Fin 2) (t : k) :
    implement ha (ECO.step gList 2 (idx i) t).mulVec := by
  refine ⟨_,(words_simple ha i t).1,fun x => ?_⟩
  funext l
  simp only [Function.comp_apply,mulVec,dotProduct]
  rw [←Equiv.sum_comp (gSlot ha)]
  simp only [pos_mat ha]
theorem minus (ha : Good 2 a) (i : Fin 2) (t : k) :
    implement ha (fun x => (ECO.step gList 2 (idx i) t).mulVec (x ∘ rev) ∘ rev) := by
  refine ⟨_,(words_simple ha i t).2,fun x => ?_⟩
  funext l
  simp only [Function.comp_apply,mulVec,dotProduct]
  rw [←Equiv.sum_comp (gSlot ha),←Equiv.sum_comp rev (fun j =>
      ECO.step gList 2 (idx i) t (rev l) j * x (gSlot ha (rev j)))]
  have eq (j : GIdx) : rev (rev j)=j := by rcases j with _|⟨_|_,_⟩ <;> rfl
  simp only [neg_mat ha,eq]
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2]
noncomputable def act0 (t : k) (x : GIdx → k) (j : GIdx) := ![x (.inl 0) + x (.inr (false,0))*t^1,x (.inl 1),x (.inr (false,0)),x (.inr (false,1)) + x (.inr (false,2))*t^1 + x (.inr (false,3))*t^2 + x (.inr (false,4))*t^3,x (.inr (false,2)) + x (.inr (false,4))*t^2,x (.inr (false,3)) + x (.inr (false,4))*t^1,x (.inr (false,4)),x (.inr (false,5)),x (.inr (true,0)) + x (.inl 1)*t^1 + x (.inr (false,0))*t^2,x (.inr (true,1)),x (.inr (true,2)) + x (.inr (true,1))*t^1,x (.inr (true,3)) + x (.inr (true,1))*t^2,x (.inr (true,4)) + x (.inr (true,3))*t^1 + x (.inr (true,2))*t^2 + x (.inr (true,1))*t^3,x (.inr (true,5))] (gIndex j)
set_option maxHeartbeats 4000000 in
theorem act_eq0 (t : k) (x : GIdx → k) :
    (ECO.step gList 2 (idx 0) t).mulVec x = act0 t x := by
  funext l
  rcases l with j|⟨_|_,j⟩ <;> fin_cases j <;>
    norm_num [act0,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,idx,Matrix.one_apply] <;>
    (try simp (config := {decide := true})) <;> ring
noncomputable def act1 (t : k) (x : GIdx → k) (j : GIdx) := ![x (.inl 0),x (.inl 1) + x (.inr (false,1))*t^1,x (.inr (false,0)) + x (.inr (false,2))*t^1,x (.inr (false,1)),x (.inr (false,2)),x (.inr (false,3)),x (.inr (false,4)) + x (.inr (false,5))*t^1,x (.inr (false,5)),x (.inr (true,0)),x (.inr (true,1)) + x (.inl 0)*t^1 + x (.inr (false,1))*t^2,x (.inr (true,2)) + x (.inr (true,0))*t^1,x (.inr (true,3)),x (.inr (true,4)),x (.inr (true,5)) + x (.inr (true,4))*t^1] (gIndex j)
set_option maxHeartbeats 4000000 in
theorem act_eq1 (t : k) (x : GIdx → k) :
    (ECO.step gList 2 (idx 1) t).mulVec x = act1 t x := by
  funext l
  rcases l with j|⟨_|_,j⟩ <;> fin_cases j <;>
    norm_num [act1,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,idx,Matrix.one_apply] <;>
    (try simp (config := {decide := true})) <;> ring
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2]
def back (x : GIdx → k) := x ∘ rev
noncomputable def refl0 (t : k) (x : GIdx → k) (j : GIdx) := ![x (.inl 0) + x (.inl 1),x (.inl 1),x (.inr (true,0))*(t⁻¹)^2,x (.inr (false,4))*t^3,x (.inr (false,3))*t^1,x (.inr (false,2))*(t⁻¹)^1,x (.inr (false,1))*(t⁻¹)^3,x (.inr (false,5)),x (.inr (false,0))*t^2,x (.inr (true,4))*(t⁻¹)^3,x (.inr (true,3))*(t⁻¹)^1,x (.inr (true,2))*t^1,x (.inr (true,1))*t^3,x (.inr (true,5))] (gIndex j)
set_option maxHeartbeats 4200000 in
theorem ref_eq0 (t : k) (ht : t ≠ 0) (x : GIdx → k) :
    act0 t (back (act0 t⁻¹ (back (act0 t x)))) = refl0 t x := by
  have h (n : ℕ) : ((n+2:ℕ) : k)=(n:k) := by simp [CharTwo.two_eq_zero]
  funext l
  rcases l with j|⟨_|_,j⟩ <;> fin_cases j <;>
    norm_num [act0,refl0,back,rev,gIndex] <;> field_simp <;> ring_nf <;>
    (try simp [CharTwo.add_self_eq_zero,CharTwo.two_eq_zero])
  all_goals try ring_nf
  all_goals try grind [CharTwo.two_eq_zero]
noncomputable def refl1 (t : k) (x : GIdx → k) (j : GIdx) := ![x (.inl 0),x (.inl 1) + x (.inl 0),x (.inr (false,2))*t^1,x (.inr (true,1))*(t⁻¹)^2,x (.inr (false,0))*(t⁻¹)^1,x (.inr (false,3)),x (.inr (false,5))*t^1,x (.inr (false,4))*(t⁻¹)^1,x (.inr (true,2))*(t⁻¹)^1,x (.inr (false,1))*t^2,x (.inr (true,0))*t^1,x (.inr (true,3)),x (.inr (true,5))*(t⁻¹)^1,x (.inr (true,4))*t^1] (gIndex j)
set_option maxHeartbeats 4200000 in
theorem ref_eq1 (t : k) (ht : t ≠ 0) (x : GIdx → k) :
    act1 t (back (act1 t⁻¹ (back (act1 t x)))) = refl1 t x := by
  have h (n : ℕ) : ((n+2:ℕ) : k)=(n:k) := by simp [CharTwo.two_eq_zero]
  funext l
  rcases l with j|⟨_|_,j⟩ <;> fin_cases j <;>
    norm_num [act1,refl1,back,rev,gIndex] <;> field_simp <;> ring_nf <;>
    (try simp [CharTwo.add_self_eq_zero,CharTwo.two_eq_zero])
  all_goals try ring_nf
  all_goals try grind [CharTwo.two_eq_zero]
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
def coroot (v : Vec 2) (i : Fin 2) : ℤ := if i=0 then 2*v 0-3*v 1 else 2*v 1-v 0
def invCart : Fin 2 → Fin 2 → ℤ := ![![2,1],![3,2]]
theorem ginv : ∀ i j : Fin 2, ∑ b,coroot (e i) b*invCart b j = if i=j then 1 else 0 := by
  decide +kernel
def diag (i : Fin 2) (t : k) (x : GIdx → k) (j : GIdx) := t^coroot (root gList j) i * x j
set_option maxHeartbeats 1500000 in
theorem compose0 (t : k) (ht : t≠0) : refl0 t ∘ refl0 1=diag 0 t := by
  funext x j
  rcases j with j|⟨_|_,j⟩ <;> fin_cases j
  · change x (.inl 0) + x (.inl 1) + x (.inl 1) = t^(0:ℤ) * x (.inl 0)
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inl 1) = t^(0:ℤ) * x (.inl 1)
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,0))*((1:k))^2*(t⁻¹)^2 = t^(-2:ℤ) * x (.inr (false,0))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,1))*((1:k)⁻¹)^3*(t)^3 = t^(3:ℤ) * x (.inr (false,1))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,2))*((1:k)⁻¹)^1*(t)^1 = t^(1:ℤ) * x (.inr (false,2))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,3))*((1:k))^1*(t⁻¹)^1 = t^(-1:ℤ) * x (.inr (false,3))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,4))*((1:k))^3*(t⁻¹)^3 = t^(-3:ℤ) * x (.inr (false,4))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,5)) = t^(0:ℤ) * x (.inr (false,5))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,0))*((1:k)⁻¹)^2*(t)^2 = t^(2:ℤ) * x (.inr (true,0))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,1))*((1:k))^3*(t⁻¹)^3 = t^(-3:ℤ) * x (.inr (true,1))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,2))*((1:k))^1*(t⁻¹)^1 = t^(-1:ℤ) * x (.inr (true,2))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,3))*((1:k)⁻¹)^1*(t)^1 = t^(1:ℤ) * x (.inr (true,3))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,4))*((1:k)⁻¹)^3*(t)^3 = t^(3:ℤ) * x (.inr (true,4))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,5)) = t^(0:ℤ) * x (.inr (true,5))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
set_option maxHeartbeats 1500000 in
theorem compose1 (t : k) (ht : t≠0) : refl1 t ∘ refl1 1=diag 1 t := by
  funext x j
  rcases j with j|⟨_|_,j⟩ <;> fin_cases j
  · change x (.inl 0) = t^(0:ℤ) * x (.inl 0)
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inl 1) + x (.inl 0) + x (.inl 0) = t^(0:ℤ) * x (.inl 1)
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,0))*((1:k)⁻¹)^1*(t)^1 = t^(1:ℤ) * x (.inr (false,0))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,1))*((1:k))^2*(t⁻¹)^2 = t^(-2:ℤ) * x (.inr (false,1))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,2))*((1:k))^1*(t⁻¹)^1 = t^(-1:ℤ) * x (.inr (false,2))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,3)) = t^(0:ℤ) * x (.inr (false,3))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,4))*((1:k)⁻¹)^1*(t)^1 = t^(1:ℤ) * x (.inr (false,4))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (false,5))*((1:k))^1*(t⁻¹)^1 = t^(-1:ℤ) * x (.inr (false,5))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,0))*((1:k))^1*(t⁻¹)^1 = t^(-1:ℤ) * x (.inr (true,0))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,1))*((1:k)⁻¹)^2*(t)^2 = t^(2:ℤ) * x (.inr (true,1))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,2))*((1:k)⁻¹)^1*(t)^1 = t^(1:ℤ) * x (.inr (true,2))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,3)) = t^(0:ℤ) * x (.inr (true,3))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,4))*((1:k))^1*(t⁻¹)^1 = t^(-1:ℤ) * x (.inr (true,4))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
  · change x (.inr (true,5))*((1:k)⁻¹)^1*(t)^1 = t^(1:ℤ) * x (.inr (true,5))
    norm_num [add_assoc,CharTwo.add_self_eq_zero,inv_pow,mul_comm]
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 3600000 in
theorem add0 (s t : k) (x : GIdx → k) :
    act0 s (act0 t x)=act0 (s+t) x := by
  funext l
  rcases l with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [act0,act1,refl0,back,rev,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
set_option maxHeartbeats 3600000 in
theorem swap0 (s : k) (x : GIdx → k) :
    refl0 1 (act0 s x)=back (act0 s (back (refl0 1 x))) := by
  funext l
  rcases l with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [act0,act1,refl0,back,rev,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
set_option maxHeartbeats 3600000 in
theorem comm0 (s t : k) (x : GIdx → k) :
    act0 s (back (act1 t (back x)))=back (act1 t (back (act0 s x))) := by
  funext l
  rcases l with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [act0,act1,refl0,back,rev,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
set_option maxHeartbeats 3600000 in
theorem add1 (s t : k) (x : GIdx → k) :
    act1 s (act1 t x)=act1 (s+t) x := by
  funext l
  rcases l with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [act0,act1,refl1,back,rev,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
set_option maxHeartbeats 3600000 in
theorem swap1 (s : k) (x : GIdx → k) :
    refl1 1 (act1 s x)=back (act1 s (back (refl1 1 x))) := by
  funext l
  rcases l with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [act0,act1,refl1,back,rev,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
set_option maxHeartbeats 3600000 in
theorem comm1 (s t : k) (x : GIdx → k) :
    act1 s (back (act0 t (back x)))=back (act0 t (back (act1 s x))) := by
  funext l
  rcases l with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [act0,act1,refl1,back,rev,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
noncomputable def X (i : Fin 2) : k → (GIdx → k) → GIdx → k := if i=0 then act0 else act1
noncomputable def W (i : Fin 2) : k → (GIdx → k) → GIdx → k := if i=0 then refl0 else refl1
theorem Xeq (i : Fin 2) (t : k) (x : GIdx → k) :
    (ECO.step gList 2 (idx i) t).mulVec x=X i t x := by
  fin_cases i
  · exact act_eq0 _ _
  · exact act_eq1 _ _
theorem xp (ha : Good 2 a) (i : Fin 2) (t : k) (x : GIdx → k) :
    (Flag.plus a 2 i t).mulVec x ∘ gSlot ha=X i t (x ∘ gSlot ha) := by
  rw [←Xeq]
  funext l
  simp only [Function.comp_apply,mulVec,dotProduct]
  rw [←Equiv.sum_comp (gSlot ha)]
  simp only [Flag.plus,pos_mat ha]
theorem xm (ha : Good 2 a) (i : Fin 2) (t : k) (x : GIdx → k) :
    (Flag.minus a 2 i t).mulVec x ∘ gSlot ha=back (X i t (back (x ∘ gSlot ha))) := by
  rw [←Xeq]
  funext l
  simp only [back,Function.comp_apply,mulVec,dotProduct]
  rw [←Equiv.sum_comp (gSlot ha),←Equiv.sum_comp rev (fun j =>
      ECO.step gList 2 (idx i) t (rev l) j * x (gSlot ha (rev j)))]
  have eq (j : GIdx) : rev (rev j)=j := by rcases j with _|⟨_|_,_⟩ <;> rfl
  simp only [Flag.minus,neg_mat ha,eq]
theorem wr (ha : Good 2 a) (i : Fin 2) (t : k) (ht : t≠0) (x : GIdx → k) :
    (Flag.rep a 2 i t).mulVec x ∘ gSlot ha=W i t (x ∘ gSlot ha) := by
  simp only [Flag.rep,←mulVec_mulVec,xp ha,xm ha]
  fin_cases i
  · exact ref_eq0 t ht _
  · exact ref_eq1 t ht _
theorem equal (ha : Good 2 a) {A B : Matrix GIdx GIdx k}
    (h : ∀ x : GIdx → k,A.mulVec x ∘ gSlot ha=B.mulVec x ∘ gSlot ha) : A=B := by
  ext i j
  obtain ⟨i,rfl⟩ := (gSlot ha).surjective i
  have e := h (Pi.single j 1)
  rw [mulVec_single_one,mulVec_single_one] at e
  exact congrFun e i
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open Matrix ECO
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
def charge (i : Fin 2) (v : Vec 2) := coroot v i
theorem backback (x : GIdx → k) : back (back x)=x := by
  funext l
  rcases l with _|⟨_|_,_⟩ <;> rfl
theorem xadd (i : Fin 2) (s t : k) (x : GIdx → k) : X i s (X i t x)=X i (s+t) x := by
  fin_cases i
  · exact add0 _ _ _
  · exact add1 s t x
theorem laws (ha : Good 2 a) : Flag.Laws a 2 k charge where
  pax i s t := by
    apply equal ha
    intro x
    rw [←mulVec_mulVec,xp ha,xp ha,xp ha,xadd]
  may i s t := by
    apply equal ha
    intro x
    rw [←mulVec_mulVec,xm ha,xm ha,xm ha,backback,xadd]
  comm i j hij s t := by
    apply equal ha
    intro x
    simp only [←mulVec_mulVec,xp ha,xm ha]
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact comm0 _ _ _
    · exact comm1 _ _ _
    · exact False.elim (hij rfl)
  sw i t := by
    apply equal ha
    intro x
    simp only [←mulVec_mulVec,xp ha,xm ha,wr ha i _ one_ne_zero]
    fin_cases i
    · exact swap0 _ _
    · exact swap1 t (x ∘ gSlot ha)
  tor i t ht := by
    apply equal ha
    intro x
    rw [CharTwo.neg_eq,←mulVec_mulVec,wr ha i t ht,wr ha i 1 one_ne_zero]
    have e : W i t ∘ W i 1=diag i t := by
      fin_cases i
      · exact compose0 _ ht
      · exact compose1 _ ht
    rw [show W i t (W i 1 (x ∘ gSlot ha))=diag i t (x ∘ gSlot ha) from congrFun e _]
    funext l
    simp [diag,Flag.diag,charge,mulVec_diagonal,g_root ha]
  lin i u v := by
    simp [charge,coroot]
    split <;> ring
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open Matrix ECO
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
set_option maxHeartbeats 2600000 in
theorem image {x : GIdx → k} (i : Fin 2) (l : GIdx) (hx : W i 1 x l≠0) :
    ∃ j : GIdx,x j≠0 ∧ root gList l=Flag.flip charge i (root gList j) := by
  fin_cases i <;> rcases l with b|⟨_|_,b⟩ <;> fin_cases b
  · norm_num [W,refl0,gIndex] at hx
    by_cases h : x (.inl 0)=0
    · rw [h,zero_add] at hx
      exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
    · exact ⟨_,h,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl0,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    by_cases h : x (.inl 1)=0
    · rw [h,zero_add] at hx
      exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
    · exact ⟨_,h,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
  · norm_num [W,refl1,gIndex] at hx
    exact ⟨_,hx,by funext q;fin_cases q <;> rfl⟩
theorem tracking (ha : Good 2 a) : Flag.tracks (laws (k:=k) ha) := by
  intro i l j hn
  obtain ⟨l,rfl⟩ := (gSlot ha).surjective l
  have e := congrFun (wr ha i (1:k) one_ne_zero (Pi.single j 1)) l
  rw [mulVec_single_one] at e
  have h : W i (1:k) (Pi.single j 1 ∘ gSlot ha) l≠0 := by rw [←e];exact hn
  obtain ⟨b,hb,he⟩ := image i l h
  have eq : gSlot ha b=j := by
    by_contra hh
    exact hb (by simp [Pi.single_apply,hh])
  rw [←eq,g_root ha,g_root ha]
  exact he
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO
def Cart : Fin 2 → Vec 2 := ![![2, -3], ![-1, 2]]
set_option maxHeartbeats 2400000 in
theorem cart_eq : ∀ i j,charge i (e j)=Cart i j := by decide +kernel
def longest : List (Fin 2 × Vec 2) :=
  [(0, ![-1, 4]),
   (1, ![3, -4]),
   (0, ![-3, 5]),
   (1, ![2, -5]),
   (0, ![-2, 1]),
   (1, ![-1, -1])]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 7000 in
theorem verifies : Flag.verified Cart (fun _ => 1) longest=true := by decide +kernel
theorem good_path : Flag.Path charge 6 where
  self i := by rw [cart_eq];exact (show ∀ j,Cart j j=2 by decide +kernel) i
  exists_list := by
    refine ⟨longest,by rfl,?_⟩
    have e : (fun i j => charge i (ECO.e j))=Cart := funext fun i => funext (cart_eq i)
    rw [e]
    exact Flag.checked _ _ _ verifies
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2]
noncomputable def act2 (t : k) (x : GIdx → k) (j : GIdx) := ![x (.inl 0) + x (.inr (false,2))*t^1,x (.inl 1) + x (.inr (false,2))*t^1,x (.inr (false,0)) + x (.inr (false,5))*t^2,x (.inr (false,1)),x (.inr (false,2)),x (.inr (false,3)) + x (.inr (false,5))*t^1,x (.inr (false,4)),x (.inr (false,5)),x (.inr (true,0)) + x (.inr (false,1))*t^1,x (.inr (true,1)) + x (.inr (false,0))*t^1 + x (.inr (false,3))*t^2 + x (.inr (false,5))*t^3,x (.inr (true,2)) + x (.inl 0)*t^1 + x (.inl 1)*t^1 + x (.inr (false,2))*t^2,x (.inr (true,3)) + x (.inr (false,1))*t^2,x (.inr (true,4)),x (.inr (true,5)) + x (.inr (true,3))*t^1 + x (.inr (true,0))*t^2 + x (.inr (false,1))*t^3] (gIndex j)
set_option maxHeartbeats 4000000 in
theorem act_eq2 (t : k) (x : GIdx → k) :
    (ECO.step gList 2 2 t).mulVec x = act2 t x := by
  funext l
  rcases l with j|⟨_|_,j⟩ <;> fin_cases j <;>
    norm_num [act2,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,idx,Matrix.one_apply] <;>
    (try simp (config := {decide := true})) <;> ring
noncomputable def act3 (t : k) (x : GIdx → k) (j : GIdx) := ![x (.inl 0),x (.inl 1) + x (.inr (false,3))*t^1,x (.inr (false,0)) + x (.inr (false,4))*t^1,x (.inr (false,1)),x (.inr (false,2)) + x (.inr (false,5))*t^1,x (.inr (false,3)),x (.inr (false,4)),x (.inr (false,5)),x (.inr (true,0)) + x (.inr (false,5))*t^2,x (.inr (true,1)),x (.inr (true,2)) + x (.inr (false,4))*t^2,x (.inr (true,3)) + x (.inl 0)*t^1 + x (.inr (false,3))*t^2,x (.inr (true,4)) + x (.inr (true,0))*t^1 + x (.inr (false,2))*t^2 + x (.inr (false,5))*t^3,x (.inr (true,5)) + x (.inr (true,2))*t^1 + x (.inr (false,0))*t^2 + x (.inr (false,4))*t^3] (gIndex j)
set_option maxHeartbeats 4000000 in
theorem act_eq3 (t : k) (x : GIdx → k) :
    (ECO.step gList 2 3 t).mulVec x = act3 t x := by
  funext l
  rcases l with j|⟨_|_,j⟩ <;> fin_cases j <;>
    norm_num [act3,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,idx,Matrix.one_apply] <;>
    (try simp (config := {decide := true})) <;> ring
noncomputable def act4 (t : k) (x : GIdx → k) (j : GIdx) := ![x (.inl 0) + x (.inr (false,4))*t^1,x (.inl 1) + x (.inr (false,4))*t^1,x (.inr (false,0)),x (.inr (false,1)) + x (.inr (false,5))*t^1,x (.inr (false,2)),x (.inr (false,3)),x (.inr (false,4)),x (.inr (false,5)),x (.inr (true,0)) + x (.inr (false,3))*t^1,x (.inr (true,1)),x (.inr (true,2)),x (.inr (true,3)) + x (.inr (false,0))*t^1,x (.inr (true,4)) + x (.inl 0)*t^1 + x (.inl 1)*t^1 + x (.inr (false,4))*t^2,x (.inr (true,5)) + x (.inr (true,1))*t^1] (gIndex j)
set_option maxHeartbeats 4000000 in
theorem act_eq4 (t : k) (x : GIdx → k) :
    (ECO.step gList 2 4 t).mulVec x = act4 t x := by
  funext l
  rcases l with j|⟨_|_,j⟩ <;> fin_cases j <;>
    norm_num [act4,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,idx,Matrix.one_apply] <;>
    (try simp (config := {decide := true})) <;> ring
noncomputable def act5 (t : k) (x : GIdx → k) (j : GIdx) := ![x (.inl 0) + x (.inr (false,5))*t^1,x (.inl 1),x (.inr (false,0)),x (.inr (false,1)),x (.inr (false,2)),x (.inr (false,3)),x (.inr (false,4)),x (.inr (false,5)),x (.inr (true,0)),x (.inr (true,1)) + x (.inr (false,4))*t^1,x (.inr (true,2)) + x (.inr (false,3))*t^1,x (.inr (true,3)) + x (.inr (false,2))*t^1,x (.inr (true,4)) + x (.inr (false,1))*t^1,x (.inr (true,5)) + x (.inl 1)*t^1 + x (.inr (false,5))*t^2] (gIndex j)
set_option maxHeartbeats 4000000 in
theorem act_eq5 (t : k) (x : GIdx → k) :
    (ECO.step gList 2 5 t).mulVec x = act5 t x := by
  funext l
  rcases l with j|⟨_|_,j⟩ <;> fin_cases j <;>
    norm_num [act5,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_bool,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,idx,Matrix.one_apply] <;>
    (try simp (config := {decide := true})) <;> ring
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2]
noncomputable def R (j : Fin 6) (t : k) := (ECO.step gList 2 j t).mulVec
set_option maxHeartbeats 3000000 in
theorem obtain2 (t : k) (x : GIdx → k) :
    W 1 1 (R 0 t (W 1 1 x)) = R 2 t x := by
  have e : R 0 t=act0 t := funext (act_eq0 t)
  have f : R 2 t=act2 t := funext (act_eq2 t)
  rw [e,f]
  funext z
  rcases z with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [W,act0,act2,refl1,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
set_option maxHeartbeats 3000000 in
theorem obtain4 (t : k) (x : GIdx → k) :
    W 0 1 (R 1 t (W 0 1 x)) = R 4 t x := by
  have e : R 1 t=act1 t := funext (act_eq1 t)
  have f : R 4 t=act4 t := funext (act_eq4 t)
  rw [e,f]
  funext z
  rcases z with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [W,act1,act4,refl0,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
set_option maxHeartbeats 3000000 in
theorem obtain3 (t : k) (x : GIdx → k) :
    W 0 1 (R 2 t (W 0 1 x)) = R 3 t x := by
  have e : R 2 t=act2 t := funext (act_eq2 t)
  have f : R 3 t=act3 t := funext (act_eq3 t)
  rw [e,f]
  funext z
  rcases z with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [W,act2,act3,refl0,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
set_option maxHeartbeats 3000000 in
theorem obtain5 (t : k) (x : GIdx → k) :
    W 1 1 (R 4 t (W 1 1 x)) = R 5 t x := by
  have e : R 4 t=act4 t := funext (act_eq4 t)
  have f : R 5 t=act5 t := funext (act_eq5 t)
  rw [e,f]
  funext z
  rcases z with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [W,act4,act5,refl1,gIndex] <;> ring_nf <;> grind [CharTwo.two_eq_zero]
theorem Wback (i : Fin 2) (x : GIdx → k) : W i 1 (back x)=back (W i 1 x) := by
  funext z
  fin_cases i <;> rcases z with b|⟨_|_,b⟩ <;> fin_cases b <;>
    norm_num [W,refl0,refl1,gIndex,back,rev]
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
theorem triple_word (ha : Good 2 a) (i : Fin 2) (t : k) (F G H : (GIdx → k) → GIdx → k)
    (hF : ∀ x,(ECO.step gList 2 (idx i) t).mulVec x = F x)
    (hG : ∀ x,(ECO.step gList 2 (idx i) t⁻¹).mulVec x = G x)
    (hH : ∀ x,F (back (G (back (F x)))) = H x) : implement ha H := by
  have h := combine ha (plus ha i t) (combine ha (minus ha i t⁻¹) (plus ha i t))
  have e : (ECO.step gList 2 (idx i) t).mulVec ∘
      ((fun x => (ECO.step gList 2 (idx i) t⁻¹).mulVec (x ∘ rev) ∘ rev) ∘
        (ECO.step gList 2 (idx i) t).mulVec) = H := by
    funext x
    simp only [Function.comp_apply,hF,hG]
    exact hH x
  exact (congrArg (implement ha) e).mp h
theorem realize0 (ha : Good 2 a) (t : k) (ht : t≠0) : implement ha (refl0 t) :=
  triple_word ha 0 t (act0 t) (act0 t⁻¹) _ (act_eq0 _) (act_eq0 _) (ref_eq0 t ht)
theorem realize1 (ha : Good 2 a) (t : k) (ht : t≠0) : implement ha (refl1 t) :=
  triple_word ha 1 t (act1 t) (act1 t⁻¹) _ (act_eq1 _) (act_eq1 _) (ref_eq1 t ht)
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
noncomputable def shift (i : Fin 6) (t : k) (x : Fin 6 → k) (j : Fin 6) :=
  ∑ l,x l * ECO.step gList 2 i t (.inr (false,l)) (.inr (false,j))
noncomputable def lift (ha : Good 2 a) (x : Fin 6 → k) := extend 2 (x ∘ (gEquiv ha).symm)
theorem translate (ha : Good 2 a) (x : Fin 6 → k) (i : Fin 6) (t : k) :
    action (step a 2) (lift ha x) [(false,gEquiv ha i,t)] = lift ha (shift i t x) := by
  funext j
  simp only [action,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,lift,extendMul]
  have e : step a 2 (false,gEquiv ha i,t) = mat a 2 (-a (gEquiv ha i)) t := rfl
  rw [e]
  by_cases hj : ht (root a j) ≤ 0
  · rw [van ha _ _ hj]
    exact Finset.sum_eq_zero fun l _ => by rw [neg_small ha _ _ _ _ hj,mul_zero]
  rcases j with q|⟨_|_,j⟩
  · simp [root_cart,ht_zero] at hj
  · rw [root_neg,ht_neg] at hj
    have := ht_pos ha j
    omega
  · obtain ⟨j,rfl⟩ := (gEquiv ha).surjective j
    rw [←Equiv.sum_comp (gEquiv ha)]
    change (∑ l,x ((gEquiv ha).symm (gEquiv ha l))*
      mat a 2 (-a (gEquiv ha i)) t (pos 2 (gEquiv ha l)) (pos 2 (gEquiv ha j)))=
        shift i t x ((gEquiv ha).symm (gEquiv ha j))
    simp only [shifted ha,Equiv.symm_apply_apply,shift]
set_option maxHeartbeats 1500000 in
theorem shift0 (x : Fin 6 → k) (t : k) : shift 0 t x = ![x 0,x 1,x 2 + x 1*t^1,x 3 + x 1*t^2,x 4 + x 3*t^1 + x 2*t^2 + x 1*t^3,x 5] := by
  funext j
  fin_cases j <;> norm_num [shift,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,Matrix.one_apply] <;> simp (config := {decide := true}) <;> ring
set_option maxHeartbeats 1500000 in
theorem shift1 (x : Fin 6 → k) (t : k) : shift 1 t x = ![x 0,x 1,x 2 + x 0*t^1,x 3,x 4,x 5 + x 4*t^1] := by
  funext j
  fin_cases j <;> norm_num [shift,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,Matrix.one_apply] <;> simp (config := {decide := true}) <;> ring
set_option maxHeartbeats 1500000 in
theorem shift3 (x : Fin 6 → k) (t : k) : shift 3 t x = ![x 0,x 1,x 2,x 3,x 4 + x 0*t^1,x 5 + x 2*t^1] := by
  funext j
  fin_cases j <;> norm_num [shift,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,Matrix.one_apply] <;> simp (config := {decide := true}) <;> ring
set_option maxHeartbeats 1500000 in
theorem shift4 (x : Fin 6 → k) (t : k) : shift 4 t x = ![x 0,x 1,x 2,x 3,x 4,x 5 + x 1*t^1] := by
  funext j
  fin_cases j <;> norm_num [shift,Fin.sum_univ_succ,g_step_mask,gCoeff,gMaskMat,gMasks,gIndex,Matrix.one_apply] <;> simp (config := {decide := true}) <;> ring
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
theorem arc (z : k) :
    shift 1 z (shift 0 z ![1,1,0,0,0,0]) = ![1,1,0,z^2,z^3,z^4] := by
  rw [shift1,shift0]
  funext j
  fin_cases j <;> simp [CharTwo.add_self_eq_zero]
  ring
def along (ha : Good 2 a) (x y : Fin 6 → k) :=
    ∃ g : List (token 6 k),(∀ u ∈ g,u.1=false) ∧
      action (step a 2) (lift ha x) g = lift ha y
theorem along.one (ha : Good 2 a) (i : Fin 6) (t : k) (x : Fin 6 → k) :
    along ha x (shift i t x) :=
  ⟨[(false,gEquiv ha i,t)],by simp,translate ha x i t⟩
theorem along.trans {ha : Good 2 a} {x y z : Fin 6 → k} (h : along ha x y) (g : along ha y z) :
    along ha x z := by
  obtain ⟨l,hl,el⟩ := h
  obtain ⟨m,hm,em⟩ := g
  refine ⟨l++m,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (hl u) (hm u)
  · rw [action_append,el,em]
theorem negative [IsAlgClosed k] (ha : Good 2 a) (x : Fin 6 → k) (h₀ : x 0=1) (h₁ : x 1=1) :
    along ha ![1,1,0,0,0,0] x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x 3) (by decide : 0<2)
  have h := (along.one ha 0 z ![1,1,0,0,0,0]).trans (along.one ha 1 z _)
  rw [arc,hz] at h
  have j := h.trans (along.one ha 1 (x 2) _)
  have l := j.trans (along.one ha 3 (x 4-z^3) _)
  let t := x 5-(z^4+z^3*x 2+x 2*(x 4-z^3))
  have g := l.trans (along.one ha 4 t _)
  convert g using 1
  rw [shift4,shift3,shift1]
  funext i
  fin_cases i <;> simp [h₀,h₁,t]
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
theorem scales (ha : Good 2 a) : prescribe a 2 k := by
  apply prescribe_of coroot invCart ginv
  intro i d
  have hd : implement ha (diag i (d:k)) := by
    fin_cases i
    · erw [←compose0 (d:k) d.ne_zero]
      exact combine ha (realize0 ha _ d.ne_zero) (realize0 ha _ one_ne_zero)
    · erw [←compose1 (d:k) d.ne_zero]
      exact combine ha (realize1 ha _ d.ne_zero) (realize1 ha _ one_ne_zero)
  obtain ⟨M,hM,h⟩ := hd
  have eq : M=diagonal (fun j => (d:k)^coroot (root a j) i) := by
    ext l j
    change M.col j l = (diagonal (fun j => (d:k)^coroot (root a j) i)).col j l
    rw [←mulVec_single_one,←mulVec_single_one]
    obtain ⟨b,rfl⟩ := (gSlot ha).surjective l
    have e := congrFun (h (Pi.single j 1)) b
    simpa only [Function.comp_apply,diag,mulVec_diagonal,g_root ha] using e
  rw [←eq]
  exact hM
theorem start (ha : Good 2 a) : lift ha ![(1:k),1,0,0,0,0] = xi a k := by
  funext j
  rcases j with i|⟨_|_,j⟩
  · simp [lift,extend,xi,root_cart,ht_zero]
  · have := ht_pos ha j
    simp [lift,extend,xi,root_neg,ht_neg,show -ht (a j) ≠ 1 by omega]
  · obtain ⟨j,rfl⟩ := (gEquiv ha).surjective j
    simp only [lift,extend,xi,root_pos,Function.comp_apply,Equiv.symm_apply_apply,gEquiv_eq ha]
    fin_cases j <;> norm_num [ht,gList,Fin.sum_univ_succ]
theorem all_simple [IsAlgClosed k] (ha : Good 2 a)
    (y : Fin 6 → k) (hy : ∀ j,wt a j=1 → y j≠0) :
    extend 2 y ∈ Set.range (action (step a 2) (xi a k)) := by
  refine nonzero_simple ha (scales ha) ?_ y hy
  intro x hx
  obtain ⟨g,_,h⟩ := negative ha (x ∘ gEquiv ha)
    (hx _ (by rw [g_wt ha];norm_num [wt,ht,gList,Fin.sum_univ_succ]))
    (hx _ (by rw [g_wt ha];norm_num [wt,ht,gList,Fin.sum_univ_succ]))
  rw [start ha] at h
  exact ⟨g,by simpa [lift,Function.comp_def] using h⟩
end LiuOpen.G2
end

section
namespace LiuOpen.G2
open ECO Matrix
variable {k : Type} [Field k] [CharP k 2] {a : Fin 6 → Vec 2}
theorem full_pos (ha : Good 2 a) (i : Fin 6) (t : k) (l j : GIdx) :
    mat a 2 (gList i) t (gSlot ha l) (gSlot ha j) = ECO.step gList 2 i t l j := by
  rw [←g_step ha,←gEquiv_eq ha]
  rfl
theorem full_neg (ha : Good 2 a) (i : Fin 6) (t : k) (l j : GIdx) :
    mat a 2 (-gList i) t (gSlot ha l) (gSlot ha j) = ECO.step gList 2 i t (rev l) (rev j) := by
  rw [all_reversed,comm ha,comm ha,full_pos ha]
theorem rp (ha : Good 2 a) (i : Fin 6) (t : k) (x : GIdx → k) :
    (mat a 2 (gList i) t).mulVec x ∘ gSlot ha=R i t (x ∘ gSlot ha) := by
  funext l
  simp only [Function.comp_apply,mulVec,dotProduct,R]
  rw [←Equiv.sum_comp (gSlot ha)]
  simp only [full_pos ha]
theorem rm (ha : Good 2 a) (i : Fin 6) (t : k) (x : GIdx → k) :
    (mat a 2 (-gList i) t).mulVec x ∘ gSlot ha=back (R i t (back (x ∘ gSlot ha))) := by
  funext l
  simp only [R,back,Function.comp_apply,mulVec,dotProduct]
  rw [←Equiv.sum_comp (gSlot ha),←Equiv.sum_comp rev (fun j =>
      ECO.step gList 2 i t (rev l) j * x (gSlot ha (rev j)))]
  have eq (j : GIdx) : rev (rev j)=j := by rcases j with _|⟨_|_,_⟩ <;> rfl
  simp only [full_neg ha,eq]
def paired (a : Fin 6 → Vec 2) (i : Fin 6) (t : k) :=
  Flag.Simple a 2 (mat a 2 (gList i) t) ∧ Flag.Simple a 2 (mat a 2 (-gList i) t)
theorem transfer (ha : Good 2 a) (i : Fin 2) (j l : Fin 6) (t : k)
    (he : ∀ x : GIdx → k,W i 1 (R j t (W i 1 x))=R l t x)
    (h : paired a j t) : paired a l t := by
  have hw := Flag.simple_rep a 2 i (1:k)
  constructor
  · have eq : Flag.rep a 2 i (1:k)*mat a 2 (gList j) t*Flag.rep a 2 i 1=mat a 2 (gList l) t := by
      apply equal ha
      intro x
      simp only [←mulVec_mulVec,wr ha i _ one_ne_zero,rp ha,he]
    rw [←eq]
    exact .mul (.mul hw h.1) hw
  · have eq : Flag.rep a 2 i (1:k)*mat a 2 (-gList j) t*Flag.rep a 2 i 1=mat a 2 (-gList l) t := by
      apply equal ha
      intro x
      simp only [←mulVec_mulVec,wr ha i _ one_ne_zero,rm ha]
      rw [←Wback i (x ∘ gSlot ha),Wback,he]
    rw [←eq]
    exact .mul (.mul hw h.2) hw
theorem generated (ha : Good 2 a) : Flag.generates a 2 k := by
  rintro ⟨s,i,t⟩
  obtain ⟨j,rfl⟩ := (gEquiv ha).surjective i
  have base (b : Fin 2) : paired a (idx b) t := by
    unfold paired
    rw [simple_root]
    exact ⟨.pos _ _,.neg _ _⟩
  have u := transfer ha 1 0 2 t (obtain2 t) (base 0)
  have v := transfer ha 0 1 4 t (obtain4 t) (base 1)
  have h : paired a j t := by
    fin_cases j
    · exact base 0
    · exact base 1
    · exact u
    · exact transfer ha 0 2 3 t (obtain3 t) u
    · exact v
    · exact transfer ha 1 4 5 t (obtain5 t) v
  cases s <;> simp only [step,gEquiv_eq ha] <;> first | exact h.1 | exact h.2
theorem closed_cone [IsAlgClosed k] (ha : Good 2 a) :
    cl (nil a 2 k)=nil a 2 k ∧
    Flag.param (Set.range (action (LiuOpen.step a 2) (xi a k))) (nil a 2 k) (2*6) :=
  Flag.incidence ha (laws ha) (tracking ha) good_path (generated ha) (all_simple ha)
end LiuOpen.G2
end
namespace LiuOpen
open ECO
variable {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
theorem lowerResult (hp : p=2 ∨ p=5)
    {a : Fin (if p=2 then 6 else 120) → Vec (if p=2 then 2 else 8)}
    (ha : Good p a) : lower a p k := by
  obtain ⟨q,C,D,F,G,hq,h,hsc,_⟩ := ECO.orbit (k:=k) hp ha
  refine fromPositive ha (by omega) q C D F G hq (fun x => (h x).1)
    (fun x => (h x).2.2.1) ?_ (fun s x => (hsc s x).2)
  intro x
  rw [←ECO.ev_pol a p x]
  exact (h x).2.2.2
end LiuOpen

namespace LiuOpen
theorem answer (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p]
    (hp : p = 2 ∨ p = 5)
    (a : Fin (if p=2 then 6 else 120) → ECO.Vec (if p=2 then 2 else 8))
    (ha : ECO.Good p a) : Geo.result a p k := by
  rcases hp with rfl | rfl
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact Geo.finish ha (G2.laws ha) (G2.generated ha)
      (G2.all_simple ha) (G2.closed_cone ha)
      (lowerResult (p:=2) (.inl rfl) ha)
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact Geo.finish ha (E8.laws ha) (E8.generated ha)
      (E8.all_simple ha) (E8.closed_cone ha)
      (lowerResult (p:=5) (.inr rfl) ha)
end LiuOpen

/- The frozen-form adaptation below uses the decidability conversions from
CGandGameEngineLearner/goldbach-proofs
lean/Conjectures/LanglandsBridges/ExceptionalCoadjointOrbit.lean
SHA256 4b11309472378206985420e107422a4a5a17074bcf84a04ad2c1304ddd736eb2
Apache-2.0. See LICENSE in the target repository root.
Modified for both signs, arbitrary scalars and the full coadjoint action.
-/
set_option maxHeartbeats 3000000 in
theorem Conjectures.LanglandsBridges.ExceptionalOpenCoadjointOrbit : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p],
      (p = 2 ∨ p = 5) →
      let r := if p = 2 then 2 else 8
      let n := if p = 2 then 6 else 120
      let h := p + 1
      let I := Fin n
      let J := Fin r ⊕ (Bool × I)
      let V := Fin r → ℤ
      let len := fun i : Fin r => if p = 2 ∧ i.val = 1 then (3 : ℤ) else 1
      let edge := fun i j : Fin r =>
        (i.val = 0 ∧ j.val ∈ ([1, 2, 4] : List ℕ)) ∨
        (i.val = 2 ∧ j.val = 3) ∨ (4 ≤ i.val ∧ i.val + 1 = j.val)
      let B := fun x y : V =>
        (∑ i, len i * x i * y i) -
        (∑ i : Fin r, ∑ j : Fin r, if edge i j then len j * x i * y j else 0)
      let ht := fun x : V => ∑ i, x i
      ∀ a : I → V, Function.Injective a →
        (∀ v : V, (v ∈ Set.range a ↔
          (∀ i, 0 ≤ v i) ∧ (B v v = 1 ∨ (p = 2 ∧ B v v = 3)))) →
        let root : J → V := Sum.elim (fun _ => 0)
          (fun t => if t.1 then a t.2 else -(a t.2))
        let isRoot := fun v : V => v ∈ Set.range a ∨ -v ∈ Set.range a
        let e := fun i : Fin r => fun j : Fin r => if i = j then (1 : ℤ) else 0
        let step := fun d : Bool × I × k =>
          let u := if d.1 then a d.2.1 else -(a d.2.1)
          let t := d.2.2
          Matrix.of fun l j : J =>
            let v := root j
            (if l = j then (1 : k) else 0) +
            match j with
            | Sum.inl q =>
                let z := (B u (e q) + B (e q) u) / len q
                if root l = u then -(z : k) * t else 0
            | Sum.inr _ =>
                if v = -u then
                  (match l with
                  | Sum.inl q =>
                      let z := u q * len q / B u u
                      (-(z : k) * t)
                  | Sum.inr _ => if root l = u then t ^ 2 else 0)
                else
                  let b := ((Finset.range 3).filter (fun j =>
                    isRoot (v - (j + 1) • u))).card
                  let sign : k := if B u v % 2 = 0 then 1 else -1
                  ∑ d ∈ Finset.Icc (1 : ℕ) 3,
                    if root l = v + d • u then sign * (Nat.choose (b + d) d : k) * t ^ d
                    else 0
        let act := fun (y : J → k) (g : List (Bool × I × k)) =>
          fun j : J => ∑ l : J, y l * ((g.map step).prod l j)
        let ξ := fun j : J => if ht (root j) = 1 then (1 : k) else 0
        let O := Set.range (act ξ)
        let N : Set (J → k) := {y | ∃ b : J → k,
          (∀ j : J, ht (root j) ≤ 0 → b j = 0) ∧ y ∈ Set.range (act b)}
        let H := MvPolynomial.vanishingIdeal k N
        let T := fun x : J → k => {v : J → k | ∀ f ∈ H,
          ∑ j : J, MvPolynomial.eval x (MvPolynomial.pderiv j f) * v j = 0}
        let w := fun i : I => ht (a i)
        MvPolynomial.zeroLocus k H = N ∧ H.IsPrime ∧
        ringKrullDim (MvPolynomial J k ⧸ H) = ↑(2 * n) ∧
        O ⊆ N ∧
        (∀ x ∈ O, ∃ f : MvPolynomial J k, MvPolynomial.eval x f ≠ 0 ∧
          ∀ y ∈ N, MvPolynomial.eval y f ≠ 0 → y ∈ O) ∧
        (∀ x ∈ O, ∃ L : ((I ⊕ I) → k) →ₗ[k] (J → k),
          Function.Injective L ∧ Set.range L = T x) ∧
        ∃ (q : I) (L : ((I ⊕ I) → k) →ₗ[k] (J → k)),
          w q = (h : ℤ) ∧ Function.Injective L ∧ Set.range L = T ξ ∧
          let deg : I ⊕ I → ℤ := Sum.elim (fun i => 1 - w i)
            (fun i => if i = q then ((p * h : ℕ) : ℤ) else w i)
          ∀ (s : kˣ) (x : (I ⊕ I) → k) (j : J),
            L (fun i => (s : k) ^ deg i * x i) j =
              (s : k) ^ (1 - ht (root j)) * L x j) := by
  intro k _ _ p _ hp r n h I J V len edge B ht a ha hr root isRoot e step act ξ O N H T w
  have hB : B = ECO.B (r := r) p := by
    funext x y
    dsimp only [B,ECO.B]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : edge i j
    · rw [ite_eq_left he, ite_eq_left (show ECO.edge i j from he)]
      rfl
    · rw [ite_eq_right he, ite_eq_right (show ¬ ECO.edge i j from he)]
  rw [hB] at hr
  have hg : ECO.Good p a := ⟨ha,hr⟩
  have hstep : step = LiuOpen.step a p (k:=k) := by
    dsimp only [step]
    rw [hB]
    funext i
    apply Matrix.ext
    intro l j
    cases j <;> cases l <;> dsimp only [LiuOpen.step,LiuOpen.mat, Matrix.of_apply,
      ECO.isRoot, isRoot, root, ECO.root,ECO.len,len,e,ECO.e] <;> congr!
    all_goals
      exact (fun (P : ℕ → Prop) (u v : DecidablePred P) =>
        congrArg (fun d => @Finset.filter ℕ P d) (Subsingleton.elim u v)) _ _ _
  have hN : N=LiuOpen.nil a p k := by
    dsimp only [N,act]
    rw [hstep]
    rfl
  obtain ⟨hcl,hpr,hd,hin,hop,htan,hwt⟩ := LiuOpen.answer k p hp a hg
  have dim : ringKrullDim (MvPolynomial J k ⧸ H)=↑(2*n) := by
    have e := congrArg (fun S : Set (J → k) => ringKrullDim (MvPolynomial J k ⧸ MvPolynomial.vanishingIdeal k S)) hN
    exact e.trans hd
  refine ⟨?_,?_,dim,?_,?_,?_,?_⟩
  all_goals dsimp only [T,H,O,N,act];simp only [hstep]
  · exact hcl
  · exact hpr
  · exact hin
  · exact hop
  · exact htan
  · exact hwt
