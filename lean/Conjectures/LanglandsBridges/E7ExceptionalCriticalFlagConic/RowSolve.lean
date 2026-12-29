import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.RowTable
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.DirectionDefs
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.GradingBasic

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] {S : Finset L} {l : L → K} {m n : Space K}


theorem system_obs (hs : system l n) : l theta = 0 ∧ obs l = 0 := by
  have h := (block_iff l n).mp hs
  constructor
  · exact (add_zero (l key16)).symm.trans h.h16
  · change l key12 + l key11 = 0
    linear_combination h.h12 + h.h11

private def addr (a : L) : Fin 17 :=
  if a = key0 then 0 else
  if a = key1 then 1 else
  if a = key2 then 2 else
  if a = key3 then 3 else
  if a = key4 then 4 else
  if a = key5 then 5 else
  if a = key6 then 6 else
  if a = key7 then 7 else
  if a = key8 then 8 else
  if a = key9 then 9 else
  if a = key10 then 10 else
  if a = key11 then 11 else
  if a = key12 then 12 else
  if a = key13 then 13 else
  if a = key14 then 14 else
  if a = key15 then 15 else
  16


-- Fix the free coordinate at slope to zero, leaving the height-six input c.
private def liftRows (l : L → K) (c : K) (a : L) : K :=
  (![c,
     l key0,
     l key1,
     0,
     l key2,
     l key4,
     l key3 - l key4,
     l key6 - l key5,
     l key6,
     -l key8 - l key7,
     -l key8,
     l key9,
     l key10 + l key9,
     l key11,
     l key13,
     -l key14,
     -l key15] : Fin 17 → K) (addr a)

theorem system_exists (hS : table S) (l : L → K) (ht : l theta = 0)
    (hb : obs l = 0) (c : K) :
    ∃ n : Space K, top n ∧ system l n ∧ coord n low = c := by
  let n := rad S (liftRows l c)
  have f0 : coord n key0 = c := by
    rw [show coord n key0 = liftRows l c key0 from
      coord_rad hS _ (by unfold out; decide +kernel : out key0)]
    unfold liftRows
    rw [show addr key0 = 0 by decide +kernel]
    rfl
  have f1 : coord n key1 = l key0 := by
    rw [show coord n key1 = liftRows l c key1 from
      coord_rad hS _ (by unfold out; decide +kernel : out key1)]
    unfold liftRows
    rw [show addr key1 = 1 by decide +kernel]
    rfl
  have f2 : coord n key2 = l key1 := by
    rw [show coord n key2 = liftRows l c key2 from
      coord_rad hS _ (by unfold out; decide +kernel : out key2)]
    unfold liftRows
    rw [show addr key2 = 2 by decide +kernel]
    rfl
  have f3 : coord n key3 = 0 := by
    rw [show coord n key3 = liftRows l c key3 from
      coord_rad hS _ (by unfold out; decide +kernel : out key3)]
    unfold liftRows
    rw [show addr key3 = 3 by decide +kernel]
    rfl
  have f4 : coord n key4 = l key2 := by
    rw [show coord n key4 = liftRows l c key4 from
      coord_rad hS _ (by unfold out; decide +kernel : out key4)]
    unfold liftRows
    rw [show addr key4 = 4 by decide +kernel]
    rfl
  have f5 : coord n key5 = l key4 := by
    rw [show coord n key5 = liftRows l c key5 from
      coord_rad hS _ (by unfold out; decide +kernel : out key5)]
    unfold liftRows
    rw [show addr key5 = 5 by decide +kernel]
    rfl
  have f6 : coord n key6 = l key3 - l key4 := by
    rw [show coord n key6 = liftRows l c key6 from
      coord_rad hS _ (by unfold out; decide +kernel : out key6)]
    unfold liftRows
    rw [show addr key6 = 6 by decide +kernel]
    rfl
  have f7 : coord n key7 = l key6 - l key5 := by
    rw [show coord n key7 = liftRows l c key7 from
      coord_rad hS _ (by unfold out; decide +kernel : out key7)]
    unfold liftRows
    rw [show addr key7 = 7 by decide +kernel]
    rfl
  have f8 : coord n key8 = l key6 := by
    rw [show coord n key8 = liftRows l c key8 from
      coord_rad hS _ (by unfold out; decide +kernel : out key8)]
    unfold liftRows
    rw [show addr key8 = 8 by decide +kernel]
    rfl
  have f9 : coord n key9 = -l key8 - l key7 := by
    rw [show coord n key9 = liftRows l c key9 from
      coord_rad hS _ (by unfold out; decide +kernel : out key9)]
    unfold liftRows
    rw [show addr key9 = 9 by decide +kernel]
    rfl
  have f10 : coord n key10 = -l key8 := by
    rw [show coord n key10 = liftRows l c key10 from
      coord_rad hS _ (by unfold out; decide +kernel : out key10)]
    unfold liftRows
    rw [show addr key10 = 10 by decide +kernel]
    rfl
  have f11 : coord n key11 = l key9 := by
    rw [show coord n key11 = liftRows l c key11 from
      coord_rad hS _ (by unfold out; decide +kernel : out key11)]
    unfold liftRows
    rw [show addr key11 = 11 by decide +kernel]
    rfl
  have f12 : coord n key12 = l key10 + l key9 := by
    rw [show coord n key12 = liftRows l c key12 from
      coord_rad hS _ (by unfold out; decide +kernel : out key12)]
    unfold liftRows
    rw [show addr key12 = 12 by decide +kernel]
    rfl
  have f13 : coord n key13 = l key11 := by
    rw [show coord n key13 = liftRows l c key13 from
      coord_rad hS _ (by unfold out; decide +kernel : out key13)]
    unfold liftRows
    rw [show addr key13 = 13 by decide +kernel]
    rfl
  have f14 : coord n key14 = l key13 := by
    rw [show coord n key14 = liftRows l c key14 from
      coord_rad hS _ (by unfold out; decide +kernel : out key14)]
    unfold liftRows
    rw [show addr key14 = 14 by decide +kernel]
    rfl
  have f15 : coord n key15 = -l key14 := by
    rw [show coord n key15 = liftRows l c key15 from
      coord_rad hS _ (by unfold out; decide +kernel : out key15)]
    unfold liftRows
    rw [show addr key15 = 15 by decide +kernel]
    rfl
  have f16 : coord n key16 = -l key15 := by
    rw [show coord n key16 = liftRows l c key16 from
      coord_rad hS _ (by unfold out; decide +kernel : out key16)]
    unfold liftRows
    rw [show addr key16 = 16 by decide +kernel]
    rfl

  refine ⟨n, top_rad hS _, (block_iff l n).mpr ?_, f0⟩
  constructor
  · rw [f1]
    ring
  · rw [f2]
    ring
  · rw [f4, f3]
    ring
  · rw [f5, f6]
    ring
  · rw [f5]
    ring
  · rw [f7, f8]
    ring
  · rw [f8]
    ring
  · rw [f9, f10]
    ring
  · rw [f10]
    ring
  · rw [f11]
    ring
  · rw [f11, f12]
    ring
  · rw [f13]
    ring
  · rw [f13]
    exact hb
  · rw [f14]
    ring
  · rw [f15]
    ring
  · rw [f16]
    ring
  · exact (add_zero (l key16)).trans ht

private theorem along0 (n : Space K) (t : K) :
    coord (n + t • dir K) key0 = coord n key0 := by
  have hr : Rt key0 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key0 ≠ slope),
    ite_eq_right (by decide +kernel : key0 ≠ side)]
  ring

private theorem along1 (n : Space K) (t : K) :
    coord (n + t • dir K) key1 = coord n key1 := by
  have hr : Rt key1 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key1 ≠ slope),
    ite_eq_right (by decide +kernel : key1 ≠ side)]
  ring

private theorem along2 (n : Space K) (t : K) :
    coord (n + t • dir K) key2 = coord n key2 := by
  have hr : Rt key2 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key2 ≠ slope),
    ite_eq_right (by decide +kernel : key2 ≠ side)]
  ring

private theorem along3 (n : Space K) (t : K) :
    coord (n + t • dir K) key3 = coord n key3 + t := by
  have hr : Rt key3 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_left (show key3 = slope from rfl),
    ite_eq_right (by decide +kernel : key3 ≠ side)]
  ring

private theorem along4 (n : Space K) (t : K) :
    coord (n + t • dir K) key4 = coord n key4 - t := by
  have hr : Rt key4 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key4 ≠ slope),
    ite_eq_left (show key4 = side from rfl)]
  ring

private theorem along5 (n : Space K) (t : K) :
    coord (n + t • dir K) key5 = coord n key5 := by
  have hr : Rt key5 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key5 ≠ slope),
    ite_eq_right (by decide +kernel : key5 ≠ side)]
  ring

private theorem along6 (n : Space K) (t : K) :
    coord (n + t • dir K) key6 = coord n key6 := by
  have hr : Rt key6 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key6 ≠ slope),
    ite_eq_right (by decide +kernel : key6 ≠ side)]
  ring

private theorem along7 (n : Space K) (t : K) :
    coord (n + t • dir K) key7 = coord n key7 := by
  have hr : Rt key7 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key7 ≠ slope),
    ite_eq_right (by decide +kernel : key7 ≠ side)]
  ring

private theorem along8 (n : Space K) (t : K) :
    coord (n + t • dir K) key8 = coord n key8 := by
  have hr : Rt key8 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key8 ≠ slope),
    ite_eq_right (by decide +kernel : key8 ≠ side)]
  ring

private theorem along9 (n : Space K) (t : K) :
    coord (n + t • dir K) key9 = coord n key9 := by
  have hr : Rt key9 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key9 ≠ slope),
    ite_eq_right (by decide +kernel : key9 ≠ side)]
  ring

private theorem along10 (n : Space K) (t : K) :
    coord (n + t • dir K) key10 = coord n key10 := by
  have hr : Rt key10 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key10 ≠ slope),
    ite_eq_right (by decide +kernel : key10 ≠ side)]
  ring

private theorem along11 (n : Space K) (t : K) :
    coord (n + t • dir K) key11 = coord n key11 := by
  have hr : Rt key11 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key11 ≠ slope),
    ite_eq_right (by decide +kernel : key11 ≠ side)]
  ring

private theorem along12 (n : Space K) (t : K) :
    coord (n + t • dir K) key12 = coord n key12 := by
  have hr : Rt key12 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key12 ≠ slope),
    ite_eq_right (by decide +kernel : key12 ≠ side)]
  ring

private theorem along13 (n : Space K) (t : K) :
    coord (n + t • dir K) key13 = coord n key13 := by
  have hr : Rt key13 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key13 ≠ slope),
    ite_eq_right (by decide +kernel : key13 ≠ side)]
  ring

private theorem along14 (n : Space K) (t : K) :
    coord (n + t • dir K) key14 = coord n key14 := by
  have hr : Rt key14 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key14 ≠ slope),
    ite_eq_right (by decide +kernel : key14 ≠ side)]
  ring

private theorem along15 (n : Space K) (t : K) :
    coord (n + t • dir K) key15 = coord n key15 := by
  have hr : Rt key15 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key15 ≠ slope),
    ite_eq_right (by decide +kernel : key15 ≠ side)]
  ring

private theorem along16 (n : Space K) (t : K) :
    coord (n + t • dir K) key16 = coord n key16 := by
  have hr : Rt key16 := by decide +kernel
  rw [coord_add, coord_smul, dir, coord_sub, coord_rv K _ hr, coord_rv K _ hr,
    ite_eq_right (by decide +kernel : key16 ≠ slope),
    ite_eq_right (by decide +kernel : key16 ≠ side)]
  ring


theorem system_line (hs : system l n) (t : K) :
    system l (n + t • dir K) ∧ coord (n + t • dir K) low = coord n low := by
  have h := (block_iff l n).mp hs
  refine ⟨(block_iff _ _).mpr ?_, along0 n t⟩
  constructor
  · rw [along1]
    exact h.h0
  · rw [along2]
    exact h.h1
  · rw [along4, along3]
    linear_combination h.h2
  · rw [along5, along6]
    exact h.h3
  · rw [along5]
    exact h.h4
  · rw [along7, along8]
    exact h.h5
  · rw [along8]
    exact h.h6
  · rw [along9, along10]
    exact h.h7
  · rw [along10]
    exact h.h8
  · rw [along11]
    exact h.h9
  · rw [along11, along12]
    exact h.h10
  · rw [along13]
    exact h.h11
  · rw [along13]
    exact h.h12
  · rw [along14]
    exact h.h13
  · rw [along15]
    exact h.h14
  · rw [along16]
    exact h.h15
  · exact h.h16

private theorem known (hs : system l m) (ht : system l n)
    (e0 : coord m key0 = coord n key0) (e3 : coord m key3 = coord n key3) :
    ∀ a, reg a → coord m a = coord n a := by
  have x := (block_iff _ _).mp hs
  have y := (block_iff _ _).mp ht
  have e1 : coord m key1 = coord n key1 := by
    linear_combination y.h0 - x.h0
  have e2 : coord m key2 = coord n key2 := by
    linear_combination y.h1 - x.h1
  have e4 : coord m key4 = coord n key4 := by
    linear_combination y.h2 - x.h2 - e3
  have e5 : coord m key5 = coord n key5 := by
    linear_combination y.h4 - x.h4
  have e6 : coord m key6 = coord n key6 := by
    linear_combination y.h3 - x.h3 - e5
  have e8 : coord m key8 = coord n key8 := by
    linear_combination y.h6 - x.h6
  have e7 : coord m key7 = coord n key7 := by
    linear_combination x.h5 - y.h5 + e8
  have e10 : coord m key10 = coord n key10 := by
    linear_combination x.h8 - y.h8
  have e9 : coord m key9 = coord n key9 := by
    linear_combination x.h7 - y.h7 + e10
  have e11 : coord m key11 = coord n key11 := by
    linear_combination y.h9 - x.h9
  have e12 : coord m key12 = coord n key12 := by
    linear_combination y.h10 - x.h10 + e11
  have e13 : coord m key13 = coord n key13 := by
    linear_combination y.h11 - x.h11
  have e14 : coord m key14 = coord n key14 := by
    linear_combination y.h13 - x.h13
  have e15 : coord m key15 = coord n key15 := by
    linear_combination x.h14 - y.h14
  have e16 : coord m key16 = coord n key16 := by
    linear_combination x.h15 - y.h15
  intro a ha
  rcases (reg_iff a).mp ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11
  · exact e12
  · exact e13
  · exact e14
  · exact e15
  · exact e16

theorem system_param (hs : system l m) (ht : system l n)
    (hc : coord m low = coord n low) :
    ∃ t : K, ∀ a, reg a → coord m a = coord (n + t • dir K) a := by
  let t := coord m key3 - coord n key3
  obtain ⟨h₁, h₂⟩ := system_line ht t
  refine ⟨t, known hs h₁ (hc.trans h₂.symm) ?_⟩
  rw [along3, show t = coord m key3 - coord n key3 from rfl]
  ring

end EFC
