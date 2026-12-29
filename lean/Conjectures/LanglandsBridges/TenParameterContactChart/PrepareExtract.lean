import Conjectures.LanglandsBridges.TenParameterContactChart.PrepareTerms

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Prepare

variable {R : Type} [CommRing R] {wt : I → ℕ} {p q : A R} {n : ℕ}

def strip (p : A R) := p - bind₁ (Split.drop baseIndex) p

private theorem strip_add (p q : A R) : strip (p+q) = strip p + strip q := by
  rw [strip,strip,strip,map_add,add_sub_add_comm]

private theorem strip_term (hw : ∀ i, 0 < wt i) (hp : Good wt n p)
    (u v : ℕ) (he : n + 6*u + 10*v = 30) :
    Raw wt (strip (p * X xi^u * X yi^v)) := by
  rw [strip,map_mul,map_mul,map_pow,map_pow,bind₁_X_right,bind₁_X_right,
    Split.drop_miss xi (by simp [xi,baseIndex]),Split.drop_miss yi (by simp [yi,baseIndex])]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    rw [hp.fixed hw,sub_self]
    exact Raw.zero _
  rw [hp.erase hn,zero_mul,zero_mul,sub_zero]
  exact Raw.term hp hn _ _ he

-- Thread a base coefficient and a pair of exponents through graded
-- induction. The degree equation is preserved by each variable.
private def Expand (wt : I → ℕ) (n : ℕ) (p : A R) : Prop :=
  ∀ (k : ℕ) (c : A R) (u v : ℕ), Good wt k c → n+k+6*u+10*v = 30 →
    Raw wt (strip (bind₁ (Split.drop tail) p * c * X xi^u * X yi^v))

private theorem expand (hw : ∀ i, 0 < wt i) (hx : wt xi = 6) (hy : wt yi = 10)
    (hp : Hom wt p 0 n) : Expand wt n p := by
  apply hp.by_degree (Expand wt)
  · intro n k c u v _ _
    rw [map_zero,zero_mul,zero_mul,zero_mul,strip,map_zero,sub_zero]
    exact Raw.zero _
  · intro r k c u v hc he
    rw [bind₁_C_right]
    exact strip_term hw ((Good.const wt r).mul hc) u v he
  · intro n p q h1 h2 k c u v hc he
    rw [map_add,add_mul,add_mul,add_mul,strip_add]
    exact (h1 k c u v hc he).add (h2 k c u v hc he)
  intro n p i _ ih k c u v hc he
  rw [map_mul,bind₁_X_right]
  rcases split_indices i with ⟨j,rfl⟩|rfl|rfl|⟨j,rfl⟩
  · rw [Split.drop_miss _ (base_free j),mul_assoc _ (X (Sum.inl j)) c]
    exact ih _ _ u v ((Good.param wt j).mul hc) (by omega)
  · rw [Split.drop_miss _ xi_free]
    have h := ih k c (u+1) v hc (by omega)
    convert h using 2
    rw [pow_succ]
    ring
  · rw [Split.drop_miss _ yi_free]
    have h := ih k c u (v+1) hc (by omega)
    convert h using 2
    rw [pow_succ]
    ring
  rw [Split.drop_hit,mul_zero,zero_mul,zero_mul,zero_mul,strip,map_zero,sub_zero]
  exact Raw.zero _

theorem extract (hw : ∀ i, 0 < wt i) (hx : wt xi = 6) (hy : wt yi = 10)
    (hp : Hom wt p 0 30) (hdrop : bind₁ (Split.drop tail) p = p) :
    Raw wt (strip p) := by
  have h1 : Good wt 0 (1 : A R) := by simpa only [map_one] using Good.const wt (1 : R)
  simpa only [hdrop,pow_zero,mul_one] using expand hw hx hy hp 0 1 0 0 h1 rfl

end TC.Prepare
