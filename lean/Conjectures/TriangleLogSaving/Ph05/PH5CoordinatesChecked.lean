import Conjectures.TriangleLogSaving.Ph05.PH5Coordinates
import Conjectures.TriangleLogSaving.Ph05.PH5Engine
import Conjectures.TriangleLogSaving.Ph05.PH5Packed
import Conjectures.TriangleLogSaving.Ph05.PH5Recovery

/- PH5Additional -/
section
namespace F.PH5Support.Batch
theorem big_le : bigN ≤ allBigN := by decide
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem big_prefix : ∀ n ∈ List.range bigN, triple allBigT n = triple bigT n := by
  decide +kernel
theorem big_bridge {n : Nat} (hn : n < bigN) : triple allBigT n = triple bigT n :=
  big_prefix n (List.mem_range.mpr hn)
end F.PH5Support.Batch
end

/- PH5RawProof -/
section
/- The two wider encodings contain the same signed digits, without bias. -/
namespace F.PH5Support.Batch
open Finset

theorem raw_bound (r : Raw) (i : ℕ) : |r.read i| ≤ 2^26 := by
  have h := Nat.mod_lt (r.num >>> (27*i)) (by decide : 0 < 2^27)
  have offset (u : ℕ) (hu : u < 2^27) : |(u : ℤ) - 2^26| ≤ 2^26 := by
    rw [abs_le]
    omega
  exact offset _ h

theorem rawExpand_eq (w u : ℕ) : rawExpand w u = Packed.pack w 192 (rawDigit u) := by
  rw [Packed.pack, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl

theorem raw_small (p x : ℕ) : (raw p x).small = Packed.pack 96 192 (raw p x).read :=
  rawExpand_eq 96 (rawNum p x)

theorem raw_wide (p x : ℕ) : (raw p x).wide = Packed.pack 128 192 (raw p x).read :=
  rawExpand_eq 128 (rawNum p x)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
theorem raw_table (p : Fin 5) : ∀ x ∈ rawRows p.val, ∀ i ∈ range 192,
    (raw p.val x).read i = extCoef p x i := by
  fin_cases p <;> decide +kernel

theorem raw_eq (p : Fin 5) {x i : ℕ} (hx : x ∈ rawRows p.val) (hi : i < 192) :
    (raw p.val x).read i = extCoef p x i :=
  raw_table p x hx i (mem_range.mpr hi)

theorem mem_rawRows (p : ℕ) : ∀ x ∈ extraRows, rep x ∈ rawRows p := by
  change ∀ x ∈ extraRows, rep x ∈ rawRows 0
  decide +kernel

theorem raw_rep (p : Fin 5) {x i : ℕ} (hx : x ∈ extraRows) (hi : i < 192) :
    (raw p.val (rep x)).read i = extCoef p (rep x) i :=
  raw_eq p (mem_rawRows p.val x hx) hi

theorem raw_image_zero {p : Fin 5} {n x : ℕ} {y : ℕ → ℝ}
    (hi : n < keyCount p) (hx : x ∈ (keySet p n).image rep)
    (ht : ∑ i ∈ range 26, y i = 0)
    (h0 : ∀ x ∈ keySet p n, ∑ i ∈ range 175, (coef p x i : ℝ) * y i = 0) :
    ∑ i ∈ range 175, ((raw p.val x).read (liftCol (keySet p n) i) : ℝ) * y i = 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have h := extend_zero (p := p) (q := keySet p n) (x := u) (unique_pivot hi) hu ht (h0 u hu)
  refine Eq.trans (sum_congr rfl ?_) h
  intro i hmem
  exact congrArg (fun t : ℤ => (t : ℝ) * y i)
    (raw_rep p (extra_subset hi hu) (liftCol_lt (keySet p n) (mem_range.mp hmem)))

end F.PH5Support.Batch
end

/- PH5RawGood -/
section
/-! Coordinates of representative rows under the selected orientation.
The encoded row need only agree with the extended coefficients at the
lifted indices actually occurring in the sum. -/
namespace F.PH5Support.Batch
open Finset

theorem raw_rowGood {p : Fin 5} {n x : ℕ} {y : ℕ → ℝ}
    (hn : n < keyCount p) (hx : x ∈ (keySet p n).image rep)
    (ht : ∑ i ∈ range 26, y i = 0)
    (h0 : ∀ u ∈ keySet p n, rowGood y (coef p u)) :
    rowGood y ((raw p.val x).read ∘ liftCol (keySet p n)) :=
  raw_image_zero hn hx ht h0

theorem raw_four_good {p : Fin 5} {n a b c d : ℕ} {y : ℕ → ℝ}
    (hn : n < keyCount p) (he : (keySet p n).image rep = {a,b,c,d})
    (ht : ∑ i ∈ range 26, y i = 0)
    (h0 : ∀ u ∈ keySet p n, rowGood y (coef p u)) :
    rowGood y ((raw p.val a).read ∘ liftCol (keySet p n)) ∧
    rowGood y ((raw p.val b).read ∘ liftCol (keySet p n)) ∧
    rowGood y ((raw p.val c).read ∘ liftCol (keySet p n)) ∧
    rowGood y ((raw p.val d).read ∘ liftCol (keySet p n)) := by
  have h (x : ℕ) (hx : x ∈ ({a,b,c,d} : Finset ℕ)) :=
    raw_rowGood (x := x) hn (by rw [he]; exact hx) ht h0
  exact ⟨h a (by simp),h b (by simp),h c (by simp),h d (by simp)⟩

theorem permits_lift (q : Finset ℕ) {i j k l t : ℕ} (hi : i < 175)
    (hj : j < 175) (hk : k < 175) (hl : l < 175)
    (ei : byte t 0 = liftCol q i) (ej : byte t 1 = liftCol q j)
    (ek : byte t 2 = liftCol q k) :
    permits (orient q) t (liftCol q l) = true := by
  simp [permits,ei,ej,ek,accept_lift q hi,accept_lift q hj,accept_lift q hk,accept_lift q hl]

theorem face_eval_point {i : ℕ} (hi : i < 175) (x : ℕ → ℤ) :
    eval x (i,175,175) = x i := by
  simp [eval,value,hi]

end F.PH5Support.Batch
end
