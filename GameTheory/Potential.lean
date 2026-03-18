import GameTheory.Combinatorics.Max
import GameTheory.Equilibrium.Pure

set_option autoImplicit false

universe u v

namespace GameTheory

section Potentials

variable {Player : Type u} [DecidableEq Player]
variable (Strategy : Player → Type v)

namespace Game

/-- An ordinal potential: every profitable unilateral deviation strictly raises `Φ`. -/
def IsOrdinalPotential (G : Game Strategy) (Φ : Profile Strategy → Int) : Prop :=
  ∀ (s : Profile Strategy) (i : Player) (si : Strategy i),
    G.CanImprove (Strategy := Strategy) s i si →
      Φ s < Φ (deviate Strategy s i si)

/-- An exact potential: payoff differences match potential differences exactly. -/
def IsExactPotential (G : Game Strategy) (Φ : Profile Strategy → Int) : Prop :=
  ∀ (s : Profile Strategy) (i : Player) (si : Strategy i),
    G.payoff i (deviate Strategy s i si) - G.payoff i s =
      Φ (deviate Strategy s i si) - Φ s

theorem isOrdinalPotential_of_exactPotential
    {G : Game Strategy} {Φ : Profile Strategy → Int}
    (hExact : G.IsExactPotential (Strategy := Strategy) Φ) :
    G.IsOrdinalPotential (Strategy := Strategy) Φ := by
  intro s i si hImproves
  have hPotentialDiff : 0 < Φ (deviate Strategy s i si) - Φ s := by
    rw [← hExact s i si]
    exact (Int.sub_pos).2 hImproves
  exact (Int.sub_pos).1 hPotentialDiff

end Game

namespace FiniteGame

omit [DecidableEq Player] in
theorem exists_profile_maximizing
    (G : FiniteGame Strategy) (Φ : Profile Strategy → Int) :
    ∃ s, s ∈ G.profiles ∧ ∀ t, t ∈ G.profiles → Φ t ≤ Φ s :=
  exists_argmaxOn Φ G.profiles G.nonempty_profiles

theorem pureNash_of_potential_maximizer
    (G : FiniteGame Strategy) {Φ : Profile Strategy → Int} {s : Profile Strategy}
    (hs_max : ∀ t, t ∈ G.profiles → Φ t ≤ Φ s)
    (hPotential : G.toGame.IsOrdinalPotential (Strategy := Strategy) Φ) :
    G.toGame.IsPureNash (Strategy := Strategy) s := by
  intro i si
  by_cases hLe : G.payoff i (deviate Strategy s i si) ≤ G.payoff i s
  · exact hLe
  · have hImproves : G.toGame.CanImprove (Strategy := Strategy) s i si :=
      Int.lt_of_not_ge hLe
    have hPotentialIncrease : Φ s < Φ (deviate Strategy s i si) :=
      hPotential s i si hImproves
    have hPotentialMax : Φ (deviate Strategy s i si) ≤ Φ s :=
      hs_max (deviate Strategy s i si) (G.exhaustive_profiles _)
    exact False.elim (absurd hPotentialIncrease (Int.not_lt_of_ge hPotentialMax))

theorem exists_pureNash_of_ordinalPotential
    (G : FiniteGame Strategy) {Φ : Profile Strategy → Int}
    (hPotential : G.toGame.IsOrdinalPotential (Strategy := Strategy) Φ) :
    ∃ s : Profile Strategy, G.toGame.IsPureNash (Strategy := Strategy) s := by
  obtain ⟨s, _, hs_max⟩ := G.exists_profile_maximizing (Strategy := Strategy) Φ
  exact ⟨s, G.pureNash_of_potential_maximizer (Strategy := Strategy) hs_max hPotential⟩

theorem exists_pureNash_of_exactPotential
    (G : FiniteGame Strategy) {Φ : Profile Strategy → Int}
    (hPotential : G.toGame.IsExactPotential (Strategy := Strategy) Φ) :
    ∃ s : Profile Strategy, G.toGame.IsPureNash (Strategy := Strategy) s :=
  G.exists_pureNash_of_ordinalPotential
    (Strategy := Strategy)
    (hPotential := Game.isOrdinalPotential_of_exactPotential
      (Strategy := Strategy) hPotential)

end FiniteGame

end Potentials

end GameTheory
