import Mathlib

/-! Global names used inside namespaces with their own matrix maps. -/

alias dswRoot_map_mul := map_mul
alias dswRoot_map_one := map_one
alias dswRoot_map_zero := map_zero
alias dswRoot_map_add := map_add
alias dswRoot_map_neg := map_neg
alias dswRoot_map_div₀ := map_div₀
alias dswRoot_map_inv₀ := map_inv₀
alias dswRoot_map_pow := map_pow
alias dswRoot_map_sum := map_sum
alias dswRoot_map_sub := map_sub
alias dswRoot_map_ofNat := map_ofNat
alias dswRoot_map_natCast := map_natCast

noncomputable abbrev dswRoot_normalize {α : Type*} [MonoidWithZero α] [NormalizationMonoid α]
    (x : α) := normalize x
