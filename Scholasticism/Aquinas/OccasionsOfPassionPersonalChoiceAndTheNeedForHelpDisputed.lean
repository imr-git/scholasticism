import Scholasticism.Aquinas.TheSubjectOfChoiceAndTwoCausesOfDifficultyDisputed

namespace Aquinas.OccasionsOfPassionPersonalChoiceAndTheNeedForHelpDisputed

/-- II-II.156.1, arg. 1. The objector quotes Aristotle on women and infers a bodily location for incontinence. Even the exception Aquinas himself recognizes defeats a universal conclusion from sex to defective judgment. The model assumes no sex difference in rational ability. -/
theorem a_claim_about_a_group_cannot_by_itself_decide_the_firmness_of_each_persons_practical_judgment
    {P : Type}
    (woman firmJudgment : P → Prop)
    (witness : P)
    (person : woman witness)
    (contraryInstance : firmJudgment witness) :
    ¬ (∀ p, woman p → ¬ firmJudgment p) := fun h => h witness person contraryInstance

/-- II-II.156.1, arg. 2. The objection cites Aristotle’s humoral typology. Aquinas’s distinction between occasion and sufficient cause allows a person to experience a vehement passion without following it. That distinction does not require the typology to be true. -/
theorem a_bodily_condition_that_can_intensify_a_passion_is_not_a_sufficient_cause_of_every_response_to_it
    {A : Type}
    (strong follows incontinent : A → Prop)
    (resistance : A)
    (pressure : strong resistance)
    (choice : ¬ follows resistance)
    (defect : ∀ a, incontinent a → follows a) :
    ¬ (∀ a, strong a → incontinent a) := Aquinas.IncontinenceAndDeliberation.bodily_disposition_can_be_an_occasion_without_determining_choice strong follows incontinent resistance pressure choice defect

/-- II-II.156.1, arg. 3. The objection attributes victory to the stronger passion. A contributor to a choice need not be identical with the capacity that makes it. The source’s metaphor depends on both roles being tracked. -/
theorem the_metaphor_of_victory_does_not_by_itself_identify_the_immediate_subject_of_the_choice
    {F A : Type}
    (moves chooses : F → A → Prop)
    (appetite will : F)
    (act : A)
    (passion : moves appetite act)
    (agency : chooses will act)
    (distinction : appetite ≠ will) :
    ∃ f g, moves f act ∧ chooses g act ∧ f ≠ g := ⟨appetite,will,passion,agency,distinction⟩

/-- II-II.156.1, s. c.. The contrary compares rational agency with animal appetite. Presence of appetite alone is insufficient in a case lacking a judgment that could be followed or rejected. -/
theorem aristotles_refusal_to_ascribe_incontinence_to_nonrational_animals_depends_on_requiring_a_judgment_against_which_the_choice_is_made
    {P : Type}
    (hasAppetite hasRationalJudgment strictlyIncontinent : P → Prop)
    (animal : P)
    (bodily : hasAppetite animal)
    (limitation : ¬ hasRationalJudgment animal)
    (criterion : ∀ p, strictlyIncontinent p → hasRationalJudgment p) :
    hasAppetite animal ∧ ¬ strictlyIncontinent animal := ⟨bodily,fun h => limitation (criterion animal h)⟩

/-- II-II.156.1, ad 1. Aquinas cites the valiant woman of Proverbs 31 while retaining a sexist generalization about what he supposes usual. A strong woman recognized by his own account is sufficient to refute a blanket claim of incapacity. The occurrence of such a witness establishes no frequency comparison. -/
theorem the_strong_woman_invoked_from_proverbs_defeats_the_universal_version_of_the_gendered_generalization
    {P : Type}
    (woman hasFirmJudgment : P → Prop)
    (valiant : P)
    (proverbs : woman valiant)
    (strength : hasFirmJudgment valiant) :
    (∃ p, woman p ∧ hasFirmJudgment p) ∧ ¬ (∀ p, woman p → ¬ hasFirmJudgment p) := ⟨⟨valiant,proverbs,strength⟩,fun h => h valiant proverbs strength⟩

/-- II-II.156.1, ad 2. Aquinas distinguishes an impulsive act that precedes counsel from a failure to maintain counsel already taken. His historical appeal to temperaments supplies at most an occasion in his own account. The temporal distinction can be modeled without assigning any such temperament. -/
theorem yielding_before_deliberation_and_abandoning_a_completed_judgment_are_distinct_temporal_patterns
    {A : Type}
    (deliberatedBefore yielded : A → Prop)
    (impulsive weak : A)
    (first : yielded impulsive ∧ ¬ deliberatedBefore impulsive)
    (second : yielded weak ∧ deliberatedBefore weak) :
    yielded impulsive ∧ yielded weak ∧ impulsive ≠ weak := ⟨first.1,second.1,fun h => first.2 (h ▸ second.2)⟩

/-- II-II.156.1, ad 3. Aquinas explains the image of flesh prevailing through a failure to resist. A case with strong pressure and an actual act of resistance suffices against treating the pressure as universally sufficient. -/
theorem yielding_to_an_appetite_is_not_necessitated_by_its_strength_where_resistance_remains_possible
    {A : Type}
    (strong follows incontinent : A → Prop)
    (resistance : A)
    (occasion : strong resistance)
    (choice : ¬ follows resistance)
    (account : ∀ a, incontinent a → follows a) :
    ¬ (∀ a, strong a → incontinent a) := Aquinas.IncontinenceAndDeliberation.bodily_disposition_can_be_an_occasion_without_determining_choice strong follows incontinent resistance occasion choice account

/-- II-II.156.2, arg. 1. The objection invokes Augustine on what cannot be avoided and Wisdom on the gift of continence. A person can lack an unaided capacity yet have an assisted capacity. The theological distinction blocks an inference to unconditional impossibility. -/
theorem the_appeal_to_wisdom_eight_requires_identifying_inability_without_help_with_inability_in_every_circumstance
    {P : Type}
    (unaided canWithHelp : P → Prop)
    (person : P)
    (need : ¬ unaided person)
    (available : canWithHelp person) :
    ¬ (∀ p, ¬ unaided p → ¬ canWithHelp p) := fun h => h person need available

/-- II-II.156.2, arg. 2. The objection treats the overcoming of rational judgment as the loss of judgment altogether. In the case considered Aquinas says the judgment is present and its contrary is chosen. That case contradicts the assumed implication. -/
theorem acting_against_a_judgment_is_different_from_never_having_a_judgment_to_follow
    {A : Type}
    (contraryChoice hasJudgment : A → Prop)
    (act : A)
    (yielding : contraryChoice act)
    (retained : hasJudgment act) :
    ¬ (∀ a, contraryChoice a → ¬ hasJudgment a) := fun h => h act yielding retained

/-- II-II.156.2, arg. 3. The objection cites Dionysius reading Galatians 2. Intense love of a fitting good is a witness for a figurative use outside the proper moral fault, when the latter requires a departure from reason. -/
theorem dionysiuss_description_of_pauls_divine_love_uses_a_figurative_sense_of_unrestrained_desire
    {A : Type}
    (intense fitting strictIncontinence : A → Prop)
    (paulsLove : A)
    (love : intense paulsLove)
    (divineGood : fitting paulsLove)
    (distinction : ∀ a, strictIncontinence a → ¬ fitting a) :
    ∃ a, intense a ∧ ¬ strictIncontinence a := Aquinas.IncontinenceAndDeliberation.a_figurative_use_of_unrestrained_desire_can_indicate_a_good_object intense fitting strictIncontinence paulsLove love divineGood distinction

/-- II-II.156.2, s. c.. The contrary invokes a list of faults in 2 Timothy. Once a case falls under the sense for which the listing rebukes its subject, the textual premise and its normative interpretation yield a conclusion about that case. -/
theorem pauls_rebuke_in_second_timothy_three_applies_to_the_relevant_moral_sense_of_the_listed_term
    {A : Type}
    (namedInRebuke fault : A → Prop)
    (conduct : A)
    (text : namedInRebuke conduct)
    (interpretation : ∀ a, namedInRebuke a → fault a) :
    fault conduct := interpretation conduct text

/-- II-II.156.2, ad 1. Aquinas reads John 15 together with Wisdom and Aristotle’s analogy of action through friends. The one who succeeds with help can perform the act while needing the help. The earlier theology of grace permits a particular good while expressly retaining the need for healing. -/
theorem divine_assistance_can_be_needed_for_a_good_act_while_the_assisted_person_performs_it
    {P : Type}
    (doesParticularGood inNeedOfHealing needsAid : P → Prop)
    (person : P)
    (act : doesParticularGood person)
    (condition : inNeedOfHealing person)
    (theology : ∀ p, inNeedOfHealing p → needsAid p) :
    doesParticularGood person ∧ needsAid person := Aquinas.MoralNeedForGrace.a_particular_natural_good_does_not_establish_self_sufficiency doesParticularGood inNeedOfHealing needsAid person act condition theology

/-- II-II.156.2, ad 2. The reply denies necessity in a case where the agent neglects a judgment still available. One such case blocks the inference that every failure to resist occurs outside the agent’s power. -/
theorem a_failure_to_act_on_an_available_judgment_is_compatible_with_a_continuing_capacity_to_resist
    {A : Type}
    (failsToResist ableToResist : A → Prop)
    (act : A)
    (failure : failsToResist act)
    (capacity : ableToResist act) :
    ¬ (∀ a, failsToResist a → ¬ ableToResist a) := fun h => h act failure capacity

/-- II-II.156.2, ad 3. Aquinas assigns Dionysius’s words to an analogical extension. The shared intensity leaves open the judgment about the object that marks the moral use. -/
theorem the_analogy_of_overflowing_love_does_not_make_love_of_a_good_object_an_instance_of_the_strict_fault
    {A : Type}
    (intense fitting strictFault : A → Prop)
    (love : A)
    (sweptAlong : intense love)
    (rightObject : fitting love)
    (norm : ∀ a, strictFault a → ¬ fitting a) :
    ∃ a, intense a ∧ ¬ strictFault a := Aquinas.IncontinenceAndDeliberation.a_figurative_use_of_unrestrained_desire_can_indicate_a_good_object intense fitting strictFault love sweptAlong rightObject norm

end Aquinas.OccasionsOfPassionPersonalChoiceAndTheNeedForHelpDisputed
