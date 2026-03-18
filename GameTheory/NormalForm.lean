import Init.Data.Int
import Init.Data.List
import GameTheory.Profile

set_option autoImplicit false

universe u v

namespace GameTheory

section Games

variable {Player : Type u}
variable (Strategy : Player → Type v)

/-- A strategic-form game with integer-valued payoffs. -/
structure Game where
  payoff : (i : Player) → Profile Strategy → Int

/-- A finite normal-form game, witnessed by an explicit finite list of all pure profiles. -/
structure FiniteGame extends Game Strategy where
  profiles : List (Profile Strategy)
  nonempty_profiles : profiles ≠ []
  exhaustive_profiles : ∀ s : Profile Strategy, s ∈ profiles

end Games

end GameTheory
