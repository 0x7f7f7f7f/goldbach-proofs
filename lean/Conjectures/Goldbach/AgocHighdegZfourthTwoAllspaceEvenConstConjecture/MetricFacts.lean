import Mathlib

section

/-! Norm identities with names distinct from the quartic form identities. -/

theorem Qrt2.metric_neg {A : Type*} [SeminormedAddCommGroup A] (x : A) :
    ‖-x‖ = ‖x‖ := norm_neg x

theorem Qrt2.metric_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖ := norm_prod s f

end
