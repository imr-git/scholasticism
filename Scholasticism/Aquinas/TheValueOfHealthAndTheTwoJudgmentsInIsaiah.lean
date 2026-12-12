import Scholasticism.Lombard.FirmamentAndSabbathArguments
import Scholasticism.Lombard.FirstEvilAndPrivationArguments
import Scholasticism.Aquinas.TheLostPerfectionTheRemainingSubjectAndItsAptitude

namespace Aquinas.Prima

/-- ST I. 48.1, arg. 5 Lombard’s example of a wound and health. -/
theorem greater_praise_for_health_after_a_wound_leaves_the_wound_without_intrinsic_goodness
    (Kind : Type)
    (health wound : Kind)
    (createdGood intrinsicallyGood inOrder praised privation : Kind → Prop)
    (positive : createdGood health)
    (goodness : ∀ x, createdGood x → intrinsicallyGood x)
    (woundIsLoss : privation wound)
    (lack : ∀ x, privation x → ¬ intrinsicallyGood x)
    (place : inOrder wound)
    (contrast : ∀ x, inOrder x → privation x → praised health)
    : (praised health ∧ health ≠ wound) ∧ (inOrder wound ∧ ¬ intrinsicallyGood wound) := by
  have order := Lombard.an_ordered_contrast_can_commend_a_good_without_making_the_evil_used_for_comparison_a_good_nature health wound createdGood intrinsicallyGood inOrder praised privation positive goodness woundIsLoss lack place contrast
  have d : health ≠ wound := fun e => order.2.1.2 (e ▸ order.1.1)
  exact ⟨⟨order.1.2,d⟩,order.2.1⟩

/-- ST I. 48.3, ad 4 Two judgments tested against Isaiah. -/
theorem the_speaker_who_praises_iniquity_is_distinct_from_the_speaker_who_condemns_it_while_affirming_natures_goodness
    (Person Kind Speech : Type)
    (human : Person)
    (nature iniquity : Kind)
    (goodNature defective wicked : Person → Prop)
    (good evil : Person → Kind → Prop)
    (careful inverted : Speech)
    (callsGood callsEvil : Speech → Kind → Prop)
    (rebuked : Speech → Prop)
    (vice : wicked human)
    (corrupt : ∀ x, wicked x → defective x)
    (subject : ∀ x, defective x → goodNature x)
    (natural : ∀ x, goodNature x → good x nature)
    (moral : ∀ x, wicked x → evil x iniquity)
    (opposites : ∀ x r, good x r → ¬ evil x r)
    (criterion : ∀ j, rebuked j ↔ (∃ r, (callsGood j r ∧ evil human r) ∨ (callsEvil j r ∧ good human r)))
    (rightPraise : ∀ r, callsGood careful r ↔ r = nature)
    (rightBlame : ∀ r, callsEvil careful r ↔ r = iniquity)
    (speech : callsGood inverted iniquity ∨ callsEvil inverted nature)
    : (¬ rebuked careful ∧ rebuked inverted) ∧ careful ≠ inverted := by
  have judgments := Lombard.isaiahs_rebuke_applies_to_praising_the_fault_or_condemning_the_nature_while_the_qualified_twofold_judgment_escapes_it human nature iniquity goodNature defective wicked good evil careful callsGood callsEvil rebuked vice corrupt subject natural moral opposites criterion rightPraise rightBlame
  have negative := judgments.1.2.2
  have positive := judgments.2 _ speech
  exact ⟨⟨negative,positive⟩,fun e => negative (e.symm ▸ positive)⟩

end Aquinas.Prima
