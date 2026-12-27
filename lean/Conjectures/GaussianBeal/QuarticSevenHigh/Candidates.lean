import Conjectures.GaussianBeal.QuarticSevenHigh.Coords
import Conjectures.GaussianBeal.QuarticSevenHigh.Plane

namespace GQ7H.Candidates

private def even (z : G) : Bool := decide (z.re % 2 = 0 ∧ z.im % 2 = 0)

private def half (z : G) : G := ⟨z.re/2,z.im/2⟩

private def phases (a : G) : List G :=
  if stride a = 1 then [0] else
  if stride a = 2 then [0,⟨0,1⟩,⟨1,0⟩,⟨1,1⟩] else [0,⟨0,1⟩]

private def center : G := ⟨152,152⟩

private def finish (a b d m e : G) : Option (G × Form) :=
  let x := half (a*e-b*d)
  let c := x^2 - m*(d^2-b*e)
  if 0 ≤ c.re ∧ 0 ≤ c.im ∧ 2 ≤ N c ∧ N c ≤ 93000 ∧ 31238 < N c ∧
    (2 ∣ N c → N c ≤ 47000 ∧ ¬ 4 ∣ N c) ∧ N m ^ 2 ≤ 4*N c ∧ N a ^ 4 ≤ 1024*N c then some (c,⟨a,b,d,e⟩) else none

private def sweep (a b d m e₀ : G) : List (G × Form) :=
  if even (a*e₀-b*d) then
    let P := N (a^2*stride a)
    let D := 4*(m^3+center*a^2)*orient a^2
    let T := 860*N a*P
    let R₀ := U2 ⟨a,b,d,e₀⟩*orient a
    (Plane.search D T P R₀).filterMap fun t => finish a b d m (e₀+stride a*t)
  else []

def chunk (i : ℕ) : List (G × Form) :=
  if Coords.active i then
    let (a,b,d) := Coords.triple i
    let m := b^2 - a*d
    if N m ≤ 609 then (phases a).flatMap (sweep a b d m) else []
  else []

private theorem even_sq (z v : G) (h : z^2 = 4*v) : ∃ t : G, z = 2*t := by
  have hr : z.re*z.re-z.im*z.im = 4*v.re := by
    have he := congrArg Zsqrtd.re h
    simp [pow_two] at he
    linarith
  have hi : 2*z.re*z.im = 4*v.im := by
    have he := congrArg Zsqrtd.im h
    simp [pow_two] at he
    nlinarith
  have ha : z.re = 2*(z.re/2) ∨ z.re = 2*(z.re/2)+1 := by omega
  have hb : z.im = 2*(z.im/2) ∨ z.im = 2*(z.im/2)+1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨half z,by apply Zsqrtd.ext <;> simp [half] <;> omega⟩
  · rw [ha,hb] at hr
    ring_nf at hr
    omega
  · rw [ha,hb] at hr
    ring_nf at hr
    omega
  · rw [ha,hb] at hi
    ring_nf at hi
    omega

private theorem half_even {z t : G} (he : z = 2*t) : half z = t ∧ even z = true := by
  rw [he]
  constructor
  · apply Zsqrtd.ext <;> simp [half] <;> omega
  · simp [even] <;> omega

private theorem stride_even (a : G) : ∃ u : G, a*stride a = 2*u := by
  unfold stride
  split
  · exact ⟨half a,by apply Zsqrtd.ext <;> simp [half] <;> omega⟩
  · split
    · exact ⟨⟨(a.re-a.im)/2,(a.im+a.re)/2⟩,by apply Zsqrtd.ext <;> simp <;> omega⟩
    · exact ⟨a,mul_comm _ _⟩

private theorem phase (a e : G) :
    ∃ e₀ ∈ phases a, ∃ t : G, e = e₀+stride a*t := by
  have h : stride a = 1 ∨ stride a = 2 ∨ stride a = (⟨1,1⟩ : G) := by
    unfold stride
    split
    · exact Or.inl rfl
    split
    · exact Or.inr (Or.inr rfl)
    exact Or.inr (Or.inl rfl)
  rcases h with h | h | h
  · exact ⟨0, by simp [phases,h], e, by simp [h]⟩
  · refine ⟨⟨e.re % 2,e.im % 2⟩, ?_, half e, ?_⟩
    · have hr : e.re % 2 = 0 ∨ e.re % 2 = 1 := by omega
      have hi : e.im % 2 = 0 ∨ e.im % 2 = 1 := by omega
      rw [phases,h]
      rcases hr with hr|hr <;> rcases hi with hi|hi <;> rw [hr,hi] <;> decide
    · apply Zsqrtd.ext <;> simp [h,half] <;> omega
  · let j := (e.re+e.im) % 2
    refine ⟨⟨0,j⟩,?_,⟨(e.re+e.im-j)/2,(e.im-j-e.re)/2⟩,?_⟩
    · have hj : j = 0 ∨ j = 1 := by unfold j; omega
      rw [phases,h]
      rcases hj with hj|hj <;> rw [hj] <;> decide
    · apply Zsqrtd.ext <;> simp [h,j] <;> omega

private theorem nm (x y : G) : N (x*y) = N x * N y := by
  simp only [N,Zsqrtd.norm_mul,Int.natAbs_mul]

private theorem ns (x : G) : N (x^2) = N x^2 := by rw [sq,nm,sq]

private theorem near_center (c : G) (hr : 0 ≤ c.re) (hi : 0 ≤ c.im)
    (h1 : N c ≤ 93000) : N (c-center) ≤ 215^2 := by
  rw [N,GaussianInt.natAbs_norm_eq] at h1
  have hr' : c.re.natAbs < 305 := by nlinarith
  have hi' : c.im.natAbs < 305 := by nlinarith
  have hb₁ : (c.re-152).natAbs ≤ 152 := by omega
  have hb₂ : (c.im-152).natAbs ≤ 152 := by omega
  rw [N,GaussianInt.natAbs_norm_eq,Zsqrtd.re_sub,Zsqrtd.im_sub]
  dsimp only [center]
  exact (Nat.add_le_add (Nat.mul_le_mul hb₁ hb₁) (Nat.mul_le_mul hb₂ hb₂)).trans (by decide)

private theorem sqrel (c : G) (f : Form) (hd : Disc f = 4*c) :
    (U2 f)^2 = 4*((M f)^3+c*f.a^2) := by
  calc
    _ = 4*(M f)^3+f.a^2*Disc f := by unfold U2 M Disc; ring
    _ = _ := by rw [hd]; ring

private theorem reach (c : G) (f : Form) (ha : Reg f.a)
    (hcen : N (c-center) ≤ 215^2) (hd : Disc f = 4*c)
    (hf : front (U2 f*orient f.a) = true)
    (e₀ t : G) (he : f.e = e₀+stride f.a*t) :
    t ∈ Plane.search (4*((M f)^3+center*f.a^2)*orient f.a^2)
      (860*N f.a*N (f.a^2*stride f.a)) (N (f.a^2*stride f.a))
      (U2 ⟨f.a,f.b,f.d,e₀⟩*orient f.a) := by
  let F := f.a^2*stride f.a
  have fa : f.a ≠ 0 := by
    intro ha0
    have h := ha.1
    rw [ha0,Zsqrtd.re_zero] at h
    exact (lt_irrefl (0:ℤ)) h
  have hs : stride f.a ≠ 0 := by
    unfold stride
    split
    · decide
    split <;> decide
  have hF : 0 < N F := by
    have hp := GaussianInt.norm_pos.mpr (mul_ne_zero (pow_ne_zero 2 fa) hs)
    unfold N F
    omega
  have hp : (N F : G) = F*star F := by
    have hcast : (N F : ℤ) = F.norm := GaussianInt.abs_natCast_norm F
    rw [← Int.cast_natCast, hcast,Zsqrtd.norm_eq_mul_conj]
  have heq : U2 ⟨f.a,f.b,f.d,e₀⟩*orient f.a+(N F:G)*t = U2 f*orient f.a := by
    rw [hp]
    simp only [U2,orient,F,he]
    ring
  have hne : N (orient f.a) = N F := by
    simp only [orient,F,N,Zsqrtd.norm_conj]
  have hh := of_decide_eq_true hf
  apply Plane.complete _ _ _ _ _ hF
  · rw [heq]; omega
  · rw [heq]; omega
  · rw [heq,mul_pow,sqrel c f hd]
    rw [show (4*((M f)^3+c*f.a^2))*orient f.a^2-
       4*((M f)^3+center*f.a^2)*orient f.a^2 =
       4*(c-center)*f.a^2*orient f.a^2 by ring,
       nm,nm,nm,ns,ns,hne,show N (4:G)=16 by decide]
    calc
      _ ≤ 16*215^2*N f.a^2*N F^2 := by gcongr
      _ = _ := by unfold F; ring

private theorem sweep_mem (c : G) (f : Form) (h0 : 2 ≤ N c) (h1 : N c ≤ 93000)
    (hLo : 31238 < N c) (hpar : 2 ∣ N c → N c ≤ 47000 ∧ ¬ 4 ∣ N c)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (ha : Reg f.a)
    (hf : front (U2 f*orient f.a) = true) (dc : Disc f = 4*c)
    (hma : N (M f)^2 ≤ 4*N c) (haa : N f.a^4 ≤ 1024*N c) :
    (c,f) ∈ (phases f.a).flatMap (sweep f.a f.b f.d (M f)) := by
  have hw : (f.a*f.e-f.b*f.d)^2 = 4*(c+(M f)*(f.d^2-f.b*f.e)) := by
    unfold Disc at dc
    unfold M
    linear_combination dc
  obtain ⟨w,hw'⟩ := even_sq _ _ hw
  have hm : half (f.a*f.e-f.b*f.d) = w := (half_even hw').1
  have heq : w^2 - M f*(f.d^2-f.b*f.e) = c := by
    rw [hw'] at hw
    apply mul_left_cancel₀ (show (4:G) ≠ 0 by norm_num)
    linear_combination hw
  obtain ⟨e₀,hm0,t,he⟩ := phase f.a f.e
  obtain ⟨v,hv⟩ := stride_even f.a
  have hpa : f.a*e₀-f.b*f.d = 2*(w-v*t) := by
    rw [he] at hw'
    linear_combination hw' - t*hv
  refine List.mem_flatMap.mpr ⟨e₀,hm0,?_⟩
  unfold sweep
  rw [if_pos (half_even hpa).2]
  refine List.mem_filterMap.mpr ⟨t,reach c f ha (near_center c hr hi h1) dc hf e₀ t he,?_⟩
  simp only [← he,finish,hm,heq,if_pos (And.intro hr (And.intro hi (And.intro h0
    (And.intro h1 (And.intro hLo (And.intro hpar (And.intro hma haa)))))))]
  
theorem complete (c : G) (f : Form) (p q : G) (h0 : 2 ≤ N c) (h1 : N c ≤ 93000)
    (hLo : 31238 < N c) (hpar : 2 ∣ N c → N c ≤ 47000 ∧ ¬ 4 ∣ N c)
    (hr : 0 ≤ c.re) (hi : 0 ≤ c.im) (ha : Reg f.a) (hb : Rep f.b f.a)
    (hf : front (U2 f*orient f.a) = true) (h : Hit c f p q) :
    ∃ i, i < 473000 ∧ (c,f) ∈ chunk i := by
  have han : N f.a ≤ 98 := by
    by_contra! hn
    have ht := Nat.pow_le_pow_left (show 99 ≤ N f.a from hn) 4
    have haa := h.aa
    omega
  have hm : N (M f) ≤ 609 := by
    by_contra! hn
    have ht := Nat.pow_le_pow_left (show 610 ≤ N (M f) from hn) 2
    have hma := h.ma
    omega
  obtain ⟨i,hi',active,he⟩ := Coords.complete f.a f.b f.d ha han hb hm
  refine ⟨i,hi',?_⟩
  simp only [chunk,if_pos active,he,if_pos (show N (f.b^2-f.a*f.d) ≤ 609 from hm)]
  exact sweep_mem c f h0 h1 hLo hpar hr hi ha hf h.dc h.ma h.aa

end GQ7H.Candidates
