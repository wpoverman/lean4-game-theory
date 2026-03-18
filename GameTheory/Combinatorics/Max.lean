import Init.Data.Int
import Init.Data.List

set_option autoImplicit false

universe u

namespace GameTheory

/-- A nonempty finite list of candidates contains a maximizer for any integer-valued function. -/
theorem exists_argmaxOn {α : Type u} (f : α → Int) :
    ∀ l : List α, l ≠ [] → ∃ x, x ∈ l ∧ ∀ y, y ∈ l → f y ≤ f x
  | [] => by
      intro h
      exact False.elim (h rfl)
  | [a] => by
      intro _
      refine ⟨a, by simp, ?_⟩
      intro y hy
      simp at hy
      cases hy
      exact Int.le_refl (f a)
  | a :: b :: t => by
      intro _
      have htail : b :: t ≠ [] := by
        simp
      obtain ⟨m, hm_mem, hm_max⟩ := exists_argmaxOn f (b :: t) htail
      by_cases ham : f a ≤ f m
      · refine ⟨m, by simp [hm_mem], ?_⟩
        intro y hy
        simp at hy
        cases hy with
        | inl hy_eq =>
            simpa [hy_eq] using ham
        | inr hy_tail =>
            exact hm_max y (by simpa using hy_tail)
      · refine ⟨a, by simp, ?_⟩
        intro y hy
        simp at hy
        cases hy with
        | inl hy_eq =>
            cases hy_eq
            exact Int.le_refl (f a)
        | inr hy_tail =>
            have hym : f y ≤ f m := hm_max y (by simpa using hy_tail)
            have hma : f m ≤ f a := by
              cases Int.le_total (f a) (f m) with
              | inl hle =>
                  exact False.elim (ham hle)
              | inr hge =>
                  exact hge
            exact Int.le_trans hym hma

end GameTheory
