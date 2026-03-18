import GameTheory.NormalForm

set_option autoImplicit false

universe u v

namespace GameTheory

section PureEquilibria

variable {Player : Type u} [DecidableEq Player]
variable (Strategy : Player → Type v)

namespace Game

/-- `CanImprove s i si` means that player `i` strictly gains by deviating to `si` from `s`. -/
def CanImprove (G : Game Strategy) (s : Profile Strategy) (i : Player) (si : Strategy i) : Prop :=
  G.payoff i s < G.payoff i (deviate Strategy s i si)

/-- `s` is a pure Nash equilibrium if no player can improve via a unilateral deviation. -/
def IsPureNash (G : Game Strategy) (s : Profile Strategy) : Prop :=
  ∀ (i : Player) (si : Strategy i),
    G.payoff i (deviate Strategy s i si) ≤ G.payoff i s

theorem not_canImprove
    {G : Game Strategy} {s : Profile Strategy}
    (hNash : G.IsPureNash (Strategy := Strategy) s)
    (i : Player) (si : Strategy i) :
    ¬ G.CanImprove (Strategy := Strategy) s i si := by
  intro hImprove
  exact absurd hImprove (Int.not_lt_of_ge (hNash i si))

end Game

end PureEquilibria

end GameTheory
