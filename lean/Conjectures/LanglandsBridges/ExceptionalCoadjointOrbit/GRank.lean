import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GTable

noncomputable section
open scoped Classical
namespace ECO

-- Only two root rows have height one. In these rows the integer entries can
-- be evaluated before casting into a field of characteristic two.
private def form (u v : Vec 2) := u 0 * v 0 + 3 * u 1 * v 1 - 3 * u 0 * v 1

private theorem form_eq (u v : Vec 2) : B 2 u v = form u v := g_B u v

private def col : Fin 6 → Slot 2 6 :=
  ![Sum.inl 1, Sum.inl 0, Sum.inr (false, 1), Sum.inr (false, 2), Sum.inr (false, 3),
    Sum.inr (false, 4)]

private def entry (i t : Fin 6) (j : Slot 2 6) : ℤ :=
  let u := gList i
  let v := root gList j
  match j with
  | Sum.inl q =>
    if gList t = u then -((form u (e q) + form (e q) u) / len 2 q) else 0
  | Sum.inr _ =>
    if v = -u then 0 else
      let b := ((Finset.range 3).filter (fun m => gRoot (v - (m + 1) • u) = true)).card
      let sign : ℤ := if form u v % 2 = 0 then 1 else -1
      if gList t = v + (1 : ℕ) • u then sign * (Nat.choose (b+1) 1 : ℤ) else 0

private theorem chosen_rows :
    Finset.univ.filter (fun j : Slot 2 6 => ht (root gList j) = 1) =
      {Sum.inr (true, 0), Sum.inr (true, 1)} := by
  decide +kernel

private theorem entry_table : ∀ q : Fin 6, q ≠ 3 → ∀ i : Fin 6,
    (entry i 0 (col q) + entry i 1 (col q)) % 2 = if i = q then 1 else 0 := by
  decide +kernel

private theorem entry_cast (k : Type) [Field k] (i t : Fin 6) (j : Slot 2 6) :
    gen gList k 2 i (Sum.inr (true, t)) j = (entry i t j : k) := by
  cases j with
  | inl q => simp [gen, root, entry, form_eq]
  | inr r =>
    have hf (v : Vec 2) :
        ((Finset.range 3).filter (fun m => isRoot gList (v - (m + 1) • gList i))) =
        ((Finset.range 3).filter (fun m => gRoot (v - (m + 1) • gList i) = true)) :=
      Finset.filter_congr fun m _ => g_root_iff g_good _
    simp only [gen, Matrix.of_apply, entry, hf]
    simp [root, form_eq]

private theorem tangent_col (k : Type) [Field k] [CharP k 2] (q : Fin 6) (hq : q ≠ 3) (i : Fin 6) :
    tangent gList k 2 i (col q) = if i = q then 1 else 0 := by
  simp only [tangent, xi, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, chosen_rows]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, entry_cast,
    entry_cast]
  rw [← Int.cast_add, CharP.intCast_eq_intCast_mod k 2]
  norm_num [entry_table q hq]

-- The five selected columns extract the five coefficients other than index 3.
theorem rankG {a : Fin 6 → Vec 2} (ha : Good 2 a) (k : Type) [Field k] [CharP k 2] :
    RankOK a 2 k (gEquiv ha 3) := by
  intro x hx h
  funext j
  obtain ⟨q, rfl⟩ := (gEquiv ha).surjective j
  by_cases hq : q = 3
  · subst q
    exact hx
  have hc := h (gSlot ha (col q))
  rw [← Equiv.sum_comp (gEquiv ha)] at hc
  simpa only [g_tangent ha, tangent_col k q hq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] using hc

end ECO
