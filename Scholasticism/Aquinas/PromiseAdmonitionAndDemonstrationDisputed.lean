import Scholasticism.Aquinas.PresumptionAndRightExpectationDisputed
import Scholasticism.Aquinas.HopePrecepts

namespace Aquinas.PromiseAdmonitionAndDemonstrationDisputed

/-- II-II.22.1, arg. 1. The objection treats the ordinary inclination to hope as already sufficient and applies the principle against a superfluous additional inducement. -/
theorem natural_inclination_excludes_the_need_for_instruction_only_if_it_is_sufficient_for_the_good_at_issue
    {G : Type}
    (naturallySufficient needsPrecept : G → Prop)
    (good : G)
    (sufficiency : naturallySufficient good)
    (superfluity : ∀ g, naturallySufficient g → ¬ needsPrecept g) :
    ¬ needsPrecept good := superfluity good sufficiency

/-- II-II.22.1, arg. 2. The objection appeals to the eminence of the theological virtues and the primary place of the Decalogue. -/
theorem the_decalogue_objection_requires_a_principle_that_every_command_regarding_a_principal_virtue_occurs_in_that_list
    {V : Type}
    (principal commanded explicitInDecalogue : V → Prop)
    (hope : V)
    (eminence : principal hope)
    (listed : ¬ explicitInDecalogue hope)
    (completeness : ∀ v, principal v → commanded v → explicitInDecalogue v) :
    ¬ commanded hope := fun h => listed (completeness hope eminence h)

/-- II-II.22.1, arg. 3. The objection reasons from the absence of an express prohibition of despair to absence of a command to hope. -/
theorem the_absence_of_an_express_negative_command_excludes_a_positive_one_only_if_both_forms_must_be_stated
    {A : Type}
    (positiveCommand expressProhibitionOfOpposite : A → Prop)
    (hope : A)
    (observation : ¬ expressProhibitionOfOpposite hope)
    (sameExpression : ∀ a, positiveCommand a → expressProhibitionOfOpposite a) :
    ¬ positiveCommand hope := fun h => observation (sameExpression hope h)

/-- II-II.22.1, s. c.. Augustine’s reading of John 15 refers to many instructions about faith and hope. One such attribution suffices to rebut the universal negative. -/
theorem augustines_interpretation_of_john_presupposes_scriptural_instructions_concerning_hope
    {C : Type}
    (scripturalInstruction concernsHope : C → Prop)
    (cited : C)
    (augustine : scripturalInstruction cited ∧ concernsHope cited) :
    ¬ (∀ c, scripturalInstruction c → ¬ concernsHope c) := fun h => h cited augustine.1 augustine.2

/-- II-II.22.1, ad 1. The reply distinguishes the good proportionate to human nature from the end indicated by the authority of divine promises and admonitions. -/
theorem a_natural_inclination_to_proportionate_goods_does_not_establish_sufficiency_for_a_supernatural_end
    {G : Type}
    (proportionate naturallySufficient taughtByPromise : G → Prop)
    (endGood : G)
    (supernaturalEnd : ¬ proportionate endGood)
    (scopeOfNature : ∀ g, naturallySufficient g → proportionate g)
    (promise : taughtByPromise endGood) :
    ∃ g, taughtByPromise g ∧ ¬ naturallySufficient g := ⟨endGood, promise, fun h => supernaturalEnd (scopeOfNature endGood h)⟩

/-- II-II.22.1, ad 2. Aquinas identifies promises in the first and fourth precepts as means of arousing hope at promulgation. -/
theorem promises_in_the_decalogue_can_dispose_the_hearer_toward_obedience_at_the_first_giving_of_the_law
    {P : Type}
    (hearsPromise hopes disposedToObey : P → Prop)
    (hearer : P)
    (firstGiving : hearsPromise hearer)
    (promise : ∀ p, hearsPromise p → hopes p)
    (inducement : ∀ p, hopes p → disposedToObey p) :
    disposedToObey hearer := Aquinas.HopePrecepts.a_promise_can_introduce_hope_before_a_command_is_received hearsPromise hopes disposedToObey hearer firstGiving promise inducement

/-- II-II.22.1, ad 3. Aquinas illustrates implied prohibition through honoring parents. The same reasoning can be used for hope and despair without requiring a second explicit command. -/
theorem fulfilling_a_positive_requirement_excludes_an_act_incompatible_with_its_fulfillment
    {A : Type}
    (fulfillsObligation performsRequiredAct doesContrary : A → Prop)
    (positive : ∀ a, fulfillsObligation a → performsRequiredAct a)
    (incompatibility : ∀ a, doesContrary a → ¬ performsRequiredAct a) :
    ∀ a, fulfillsObligation a → ¬ doesContrary a := fun a h c => incompatibility a c (positive a h)

/-- II-II.22.2, arg. 1. The objection classifies fear as the beginning of wisdom and assumes that every such precondition lies outside what the law commands. -/
theorem the_exclusion_of_all_beginnings_from_express_law_would_exclude_a_command_about_reverence
    {A : Type}
    (beginningOfWisdom precondition commanded : A → Prop)
    (fear : A)
    (beginning : beginningOfWisdom fear)
    (bridge : ∀ a, beginningOfWisdom a → precondition a)
    (exclusion : ∀ a, precondition a → ¬ commanded a) :
    ¬ commanded fear := exclusion fear (bridge fear beginning)

/-- II-II.22.2, arg. 2. The objection treats the command of a cause as rendering an express instruction about an effect unnecessary. -/
theorem the_argument_from_love_transfers_the_order_of_causing_an_act_to_the_order_of_giving_commands
    {A : Type}
    (causes : A → A → Prop)
    (commandGiven expressInstructionUnneeded : A → Prop)
    (love fear : A)
    (augustine : causes love fear)
    (loveCommand : commandGiven love)
    (redundancy : ∀ x y, causes x y → commandGiven x → expressInstructionUnneeded y) :
    expressInstructionUnneeded fear := redundancy love fear augustine loveCommand

/-- II-II.22.2, arg. 3. The objection treats the absence of a separate prohibition of presumption as excluding an injunction to fear God. -/
theorem the_argument_from_the_absence_of_an_express_prohibition_again_requires_separate_negative_wording
    {A : Type}
    (enjoined expressProhibitionOfContrary : A → Prop)
    (fear : A)
    (negativeObservation : ¬ expressProhibitionOfContrary fear)
    (separateWording : ∀ a, enjoined a → expressProhibitionOfContrary a) :
    ¬ enjoined fear := fun h => negativeObservation (separateWording fear h)

/-- II-II.22.2, s. c.. Deuteronomy 10 asks what God requires of Israel and names fear of the Lord. The argument interprets such a divine requirement as a precept. -/
theorem the_question_in_deuteronomy_assigns_reverence_as_a_duty_of_the_addressee
    {A : Type}
    (divinelyRequired commanded : A → Prop)
    (reverence : A)
    (deuteronomy : divinelyRequired reverence)
    (requirement : ∀ a, divinelyRequired a → commanded a) :
    commanded reverence := requirement reverence deuteronomy

/-- II-II.22.2, ad 1. The reply treats reverence and love as common internal principles of the law’s outward commands, distinguishing them from an external precondition. -/
theorem an_internal_principle_of_a_law_can_also_be_the_object_of_a_general_precept
    {A : Type}
    (internalPrinciple taughtAsGeneralPrecept : A → Prop)
    (reverence : A)
    (internal : internalPrinciple reverence)
    (generalPrecept : taughtAsGeneralPrecept reverence) :
    ¬ (∀ a, internalPrinciple a → ¬ taughtAsGeneralPrecept a) := fun h => h reverence internal generalPrecept

inductive TeachingStatement where
  | principle
  | conclusion

def StatedInitially : TeachingStatement → Prop
  | .principle => True
  | .conclusion => False

/-- II-II.22.2, ad 2. Aquinas compares giving the commands of love and fear to teaching a demonstrative science. In a two-statement model the conclusion holds under every interpretation satisfying the principle and implication, although the list of first principles contains only the former statement. -/
theorem a_conclusion_can_follow_from_a_principle_without_being_explicitly_listed_with_the_principles :
    (∀ accepts : TeachingStatement → Prop,
      (∀ s, StatedInitially s → accepts s) →
      (accepts .principle → accepts .conclusion) →
      accepts .conclusion) ∧ ¬ StatedInitially .conclusion := by
  constructor
  · intro accepts initial implication
    exact implication (initial .principle True.intro)
  · intro h
    exact h

/-- II-II.22.2, ad 3. The reply explicitly reuses the argument about hope and despair from the preceding article and applies it to reverence and presumption. -/
theorem fulfillment_of_the_precept_of_reverence_can_exclude_the_opposed_presumption_by_the_rule_for_positive_requirements
    {A : Type}
    (compliesWithPrecept exhibitsReverence presumptuous : A → Prop)
    (positive : ∀ a, compliesWithPrecept a → exhibitsReverence a)
    (contrary : ∀ a, presumptuous a → ¬ exhibitsReverence a) :
    ∀ a, compliesWithPrecept a → ¬ presumptuous a := fulfilling_a_positive_requirement_excludes_an_act_incompatible_with_its_fulfillment compliesWithPrecept exhibitsReverence presumptuous positive contrary

end Aquinas.PromiseAdmonitionAndDemonstrationDisputed
