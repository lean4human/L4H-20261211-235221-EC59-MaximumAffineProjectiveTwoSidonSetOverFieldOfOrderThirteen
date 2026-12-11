import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let IsProjectiveTwoSidon : Finset (ZMod 13) → Prop := fun A =>
      ∀ a b c : ZMod 13, b ^ 2 - a * c ≠ 0 →
        ((A.powersetCard 2).filter (fun pair =>
          ∃ u v : ZMod 13,
            u ≠ v ∧ pair = {u, v} ∧ a * u * v + b * (u + v) + c = 0)).card ≤ 2
    ∃ A : Finset (ZMod 13),
      A.card = 5 ∧ IsProjectiveTwoSidon A ∧
        ∀ B : Finset (ZMod 13), IsProjectiveTwoSidon B → B.card ≤ 5
