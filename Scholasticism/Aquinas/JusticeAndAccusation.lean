import Scholasticism.Aquinas.JusticeAndJudicialOffice

namespace Aquinas.JusticeAndAccusation

/-- II-II.68.1, co.. Aquinas separates an accusation concerning a publicly harmful matter from a private warning directed to amendment, adding a condition on the accuser’s evidence. -/
theorem the_obligation_to_accuse_depends_on_the_common_good_and_the_ability_to_prove
    {C : Type}
    (publicMatter provable obligatoryAccusation : C → Prop)
    (claim : C)
    (commonConcern : publicMatter claim)
    (unsupported : ¬ provable claim)
    (evidence : ∀ c, obligatoryAccusation c → provable c) :
    publicMatter claim ∧ ¬ obligatoryAccusation claim := ⟨commonConcern, fun h => unsupported (evidence claim h)⟩

/-- II-II.68.2, co.. The need to settle the precise accusation at judgment gives a reason to record the earlier charge. -/
theorem a_written_charge_can_preserve_what_fallible_memory_loses
    {C : Type}
    (recorded retrievable recollected : C → Prop)
    (charge : C)
    (writing : recorded charge)
    (memory : ¬ recollected charge)
    (record : ∀ c, recorded c → retrievable c) :
    retrievable charge ∧ ¬ recollected charge := ⟨record charge writing, memory⟩

/-- II-II.68.3, co.. The distinction between a public end and an unjust act toward the accused excludes deliberate falsehood as a charitable means. -/
theorem seeking_a_common_good_does_not_justify_a_false_accusation
    {A : Type}
    (claimsCommonAim falselyAccuses lawful : A → Prop)
    (claim : A)
    (publicPurpose : claimsCommonAim claim)
    (falsehood : falselyAccuses claim)
    (justice : ∀ a, lawful a → ¬ falselyAccuses a) :
    claimsCommonAim claim ∧ ¬ lawful claim := ⟨publicPurpose, fun h => justice claim h falsehood⟩

/-- II-II.68.4, co. Aquinas adds an interpretation of reciprocal justice in Exodus 21 to the equality of the parties. The countermodel distinguishes these two premises. -/
theorem equal_standing_alone_does_not_fix_a_rule_of_reciprocity :
    ∃ (standing exposure : Bool → Nat), standing true = standing false ∧
      exposure true ≠ exposure false := by
  exact ⟨fun _ => 1, fun claimant => if claimant then 0 else 1, rfl, by decide⟩

end Aquinas.JusticeAndAccusation
