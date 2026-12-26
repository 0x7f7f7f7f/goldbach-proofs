import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.WebGeometry
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows2

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C02.Graph.Power -/
noncomputable section FromC02GraphPower

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

variable {F : Frame}

def powGlue (A : F) : (n m k : ℕ) → (n + m = k) →
    (Frame.Gate _ (Frame.box _ (powReg A n) (powReg A m)) (powReg A k))
  | 0, m, k, h =>
    (Frame.seq _ ((show m = k from Nat.zero_add m ▸ h) ▸
      F.swap F.unit (powReg A m)) (F.unitor _))
  | n + 1, _, 0, h => by omega
  | n + 1, m, k + 1, h =>
    (Frame.seq _ (F.assoc A (powReg A n) (powReg A m))
      (Frame.par _ (F.id A) (powGlue A n m k (by omega))))

lemma powGlue_zero (A : F) (m : ℕ) :
    powGlue A 0 m m (Nat.zero_add m) =
    (Frame.seq _ (F.swap F.unit (powReg A m)) (F.unitor _)) := rfl

lemma powGlue_succ (A : F) (n m k : ℕ) (h : n + 1 + m = k + 1) :
    powGlue A (n + 1) m (k + 1) h =
    (Frame.seq _ (F.assoc A (powReg A n) (powReg A m))
      (Frame.par _ (F.id A) (powGlue A n m k (by omega)))) := rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromC02GraphPower

/- C02.Graph.PowerZip -/
noncomputable section FromC02GraphPowerZip

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Recode

open Conjectures.Bsd.SeedC03.HeckeWeil.G.Frame

variable {F G H : Frame} (r : Recode F G) (A : F)

def powerZip : (n : ℕ) → (Frame.Gate _ (powReg (r A) n) (r (powReg A n)))
  | 0 => r.start
  | n + 1 => (Frame.seq _ (Frame.par _ (G.id (r A)) (powerZip n)) (r.zip A (powReg A n)))

lemma powerZip_glue (n m k : ℕ) (h : n + m = k) :
    (Frame.seq _ (Frame.par _ (r.powerZip A n) (r.powerZip A m)) (Frame.seq _ (r.zip _ _) (r.map (powGlue A n m k h)))) =
      (Frame.seq _ (powGlue (r A) n m k h) (r.powerZip A k)) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    rw [powGlue_zero, powGlue_zero, powerZip]
    (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv, powReg])
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have e := (seq_eq_iff_inv ..).mp ((seq_eq_iff_inv ..).mp (ih k (by omega)))
    rw [powGlue_succ, powGlue_succ]
    (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv, e, powerZip, powReg])

lemma map_powGlue (n m k : ℕ) (h : n + m = k) :
    r.map (powGlue A n m k h) =
      (Frame.seq _ (Frame.inv _ (r.zip _ _)) (Frame.seq _ (Frame.inv _ (((Frame.par _ (r.powerZip A n) (r.powerZip A m)))))
        (Frame.seq _ (powGlue (r A) n m k h) (r.powerZip A k)))) :=
  (seq_eq_iff_inv ..).mp ((seq_eq_iff_inv ..).mp (powerZip_glue ..))

lemma refl_powerZip (n : ℕ) :
    (refl F).powerZip A n = F.id (powReg A n) := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [powerZip, ih]
    simp [refl, powReg]

lemma trans_powerZip (s : Recode G H) (n : ℕ) :
    (r.trans s).powerZip A n = (Frame.seq _ (s.powerZip (r A) n) (s.map (r.powerZip A n))) := by
  induction n with
  | zero => rfl
  | succ _ ih => (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv, powerZip, ih, powReg, trans_obj, trans_zip])

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Recode

end
end
end FromC02GraphPowerZip
