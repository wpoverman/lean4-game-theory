set_option autoImplicit false

universe u v

namespace GameTheory

section Profiles

variable {Player : Type u}
variable (Strategy : Player → Type v)

/-- A pure strategy profile picks one strategy for each player. -/
abbrev Profile := (i : Player) → Strategy i

end Profiles

section Deviations

variable {Player : Type u} [DecidableEq Player]
variable (Strategy : Player → Type v)

/-- Replace player `i`'s strategy in the profile `s` by `si`. -/
def deviate (s : Profile Strategy) (i : Player) (si : Strategy i) : Profile Strategy :=
  fun j =>
    if h : j = i then
      cast (by cases h; rfl) si
    else
      s j

@[simp] theorem deviate_eq (s : Profile Strategy) (i : Player) (si : Strategy i) :
    deviate Strategy s i si i = si := by
  simp [deviate]

@[simp] theorem deviate_ne (s : Profile Strategy) {i j : Player} (h : j ≠ i)
    (si : Strategy i) :
    deviate Strategy s i si j = s j := by
  simp [deviate, h]

end Deviations

end GameTheory
