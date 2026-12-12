-- trureturing-ref: e9f306d23b3c52f8cd5108ce0dcfc77de5d68c38
import Target
import D5.S3.Arith.FiniteFields.ProjectiveSidon13

open D5.S3.Arith.FiniteFields

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private noncomputable def qualifyingPairs (A : Finset (ZMod 13))
    (a b c : ZMod 13) : Finset (Finset (ZMod 13)) := by
  classical
  exact (A.powersetCard 2).filter fun pair =>
    ∃ u v : ZMod 13,
      u ≠ v ∧ pair = {u, v} ∧ a * u * v + b * (u + v) + c = 0

private abbrev isProjectiveTwoSidon (A : Finset (ZMod 13)) : Prop :=
  ∀ a b c : ZMod 13, b ^ 2 - a * c ≠ 0 → (qualifyingPairs A a b c).card ≤ 2

private theorem qualifyingPairs_eq (A : Finset (ZMod 13)) (a b c : ZMod 13) :
    qualifyingPairs A a b c = ProjectiveSidon.solutionPairs A a b c := by
  have equation_eq (u v : ZMod 13) :
      ProjectiveSidon.equation a b c u v = a * u * v + b * (u + v) + c := by
    unfold ProjectiveSidon.equation <;> ring
  apply Finset.ext
  intro pair
  simp only [qualifyingPairs, Finset.mem_filter, Finset.mem_powersetCard,
    ProjectiveSidon.mem_solutionPairs, equation_eq]
  constructor
  · rintro ⟨⟨hsub, _⟩, u, v, hne, rfl, heq⟩
    exact ⟨u, v, hsub (by simp), hsub (by simp), hne, rfl, heq⟩
  · rintro ⟨u, v, hu, hv, hne, rfl, heq⟩
    refine ⟨⟨?_, Finset.card_pair hne⟩, u, v, hne, rfl, heq⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv

private theorem predicateAgreement (A : Finset (ZMod 13)) :
    isProjectiveTwoSidon A ↔ ProjectiveSidon13.IsProjectiveTwoSidon A := by
  change (∀ a b c : ZMod 13,
      b ^ 2 - a * c ≠ 0 → (qualifyingPairs A a b c).card ≤ 2) ↔
    (∀ a b c : ZMod 13,
      b ^ 2 - a * c ≠ 0 → (ProjectiveSidon.solutionPairs A a b c).card ≤ 2)
  simp only [qualifyingPairs_eq]

theorem wishpool_solution : wishpool_target_prop := by
  change ∃ A : Finset (ZMod 13), A.card = 5 ∧ isProjectiveTwoSidon A ∧
    ∀ B : Finset (ZMod 13), isProjectiveTwoSidon B → B.card ≤ 5
  let witness : Finset (ZMod 13) := {0, 1, 2, 3, 4}
  have hWitness : witness.card = 5 := ProjectiveSidon13.result.1
  refine ⟨witness, hWitness, ?_, ?_⟩
  · exact (predicateAgreement witness).mpr
      ((ProjectiveSidon13.result.2 witness).mpr hWitness.le)
  · intro B hB
    exact (ProjectiveSidon13.result.2 B).mp ((predicateAgreement B).mp hB)
