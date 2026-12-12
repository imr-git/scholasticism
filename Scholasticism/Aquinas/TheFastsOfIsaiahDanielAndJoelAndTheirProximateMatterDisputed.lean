import Scholasticism.Aquinas.ThePhysicalDescriptionOfAbstinenceItsMoralMeasureAndTheConnectionOfVirtuesDisputed

namespace Aquinas.TheFastsOfIsaiahDanielAndJoelAndTheirProximateMatterDisputed

/-- II-II.147.1, arg. 1. The first objection reads Isaiah 58 as reporting a fast not accepted by God. If every virtuous act is acceptable to God, this instance defeats a universal inference from fasting alone. -/
theorem the_fast_rejected_in_isaiah_defeats_the_claim_that_every_act_matching_that_description_is_virtuous
    {A : Type}
    (fast accepted virtuous : A → Prop)
    (observance : A)
    (isaiah : fast observance ∧ ¬ accepted observance)
    (principle : ∀ a, virtuous a → accepted a) :
    ¬ (∀ a, fast a → virtuous a) := fun h => isaiah.2 (principle observance (h observance isaiah.1))

theorem lowering_an_amount_from_a_usual_level_does_not_of_itself_prove_departure_from_virtues_mean : ∃ before after due : Nat, after < before ∧ after = due ∧ ¬ after < due :=
  Aquinas.ThePhysicalDescriptionOfAbstinenceItsMoralMeasureAndTheConnectionOfVirtuesDisputed.direction_toward_less_can_terminate_at_the_rational_mean

/-- II-II.147.1, arg. 3. The objector notes that the natural state of being fasting occurs in good and bad alike. A person who has not eaten and has formed no such aim disproves the proposed identification with an intentional practice. -/
theorem a_persons_merely_not_having_eaten_before_a_meal_is_insufficient_to_attribute_a_deliberate_act_of_virtue
    {P : Type}
    (hasNotEaten deliberatelyFasts : P → Prop)
    (person : P)
    (material : hasNotEaten person)
    (noIntention : ¬ deliberatelyFasts person) :
    ¬ (∀ p, hasNotEaten p → deliberatelyFasts p) := fun h => noIntention (h person material)

/-- II-II.147.1, s. c.. The contrary cites 2 Corinthians 6. Aquinas traces three ends through chastity, Daniel’s contemplation and Joel’s penitence. The theorem instantiates the contemplative argument from the body. -/
theorem a_fast_undertaken_for_contemplation_can_illustrate_the_rational_order_presupposed_by_the_pauline_virtue_list
    {A : Type}
    (forContemplation orderedToGood virtuousUse : A → Prop)
    (fast : A)
    (daniel : forContemplation fast)
    (direction : ∀ a, forContemplation a → orderedToGood a)
    (virtue : ∀ a, orderedToGood a → virtuousUse a) :
    virtuousUse fast := Aquinas.FastingAndItsEnds.an_act_of_fasting_can_be_ordered_to_a_morally_good_end forContemplation orderedToGood virtuousUse fast daniel direction virtue

/-- II-II.147.1, ad 1. The reply explains Isaiah 58 through the distinction between goodness in kind and goodness of this performance. The principle of I–II.18 applies to the discord the prophet condemns. -/
theorem isaiahs_fast_accompanied_by_quarreling_can_have_a_fitting_object_while_failing_a_required_circumstance
    {A C : Type}
    (fittingKind fullyGood : A → Prop)
    (required present : A → C → Prop)
    (fast : A)
    (peace : C)
    (object : fittingKind fast)
    (need : required fast peace)
    (isaiah : ¬ present fast peace)
    (goodness : ∀ a c, fullyGood a → required a c → present a c) :
    fittingKind fast ∧ ¬ fullyGood fast := Aquinas.MoralGoodness.circumstance_can_spoil_an_objectively_fitting_act fittingKind fullyGood required present fast peace object need isaiah goodness

/-- II-II.147.1, ad 2. The reply identifies limits in preservation of life and ability to perform duties. Jerome’s example of giving the observance precedence over charity supplies one failure of the second condition. The inference concerns the moral ordering of obligations. -/
theorem a_practice_that_prevents_due_work_fails_a_condition_of_the_rational_measure_in_jeromes_argument
    {A : Type}
    (preventsDueWork retainsCapacity reasonableObservance : A → Prop)
    (proposed : A)
    (conflict : preventsDueWork proposed)
    (interference : ∀ a, preventsDueWork a → ¬ retainsCapacity a)
    (rule : ∀ a, reasonableObservance a → retainsCapacity a) :
    ¬ reasonableObservance proposed := fun h => interference proposed conflict (rule proposed h)

/-- II-II.147.1, ad 3. The reply distinguishes a material negation and a voluntary action with a rationale. A pair of cases makes explicit what the first predicate cannot decide concerning the second. -/
theorem the_natural_state_of_not_having_eaten_can_coincide_with_or_without_a_deliberate_purpose
    {P : Type}
    (hasEaten hasPurpose : P → Prop)
    (intending incidentally : P)
    (intentional : ¬ hasEaten intending ∧ hasPurpose intending)
    (natural : ¬ hasEaten incidentally ∧ ¬ hasPurpose incidentally) :
    (∃ p, ¬ hasEaten p ∧ hasPurpose p) ∧ (∃ p, ¬ hasEaten p ∧ ¬ hasPurpose p) := ⟨⟨intending,intentional⟩,⟨incidentally,natural⟩⟩

/-- II-II.147.2, arg. 1. The objector takes Jerome on Matthew as applying fasting to freedom from every temptation. A use extended to acts outside food disproves only the claim that every linguistic use denotes its proper matter. -/
theorem jeromes_extended_use_of_fasting_for_turning_from_every_sin_does_not_fix_the_proper_matter_of_the_term
    {A : Type}
    (calledFasting moderatesFood : A → Prop)
    (otherPractice : A)
    (jerome : calledFasting otherPractice)
    (difference : ¬ moderatesFood otherPractice) :
    ¬ (∀ a, calledFasting a → moderatesFood a) := fun h => difference (h otherPractice jerome)

/-- II-II.147.2, arg. 2. The objector uses Gregory’s image of a tithe of the year to assign the act to religion. Distinguishing the end of worship from the immediate matter suffices to permit the two ascriptions. -/
theorem gregorys_comparison_of_lent_to_a_tithe_identifies_a_religious_end_without_erasing_the_proximate_matter
    {A : Type}
    (measuresFood actOfAbstinence offeredToGod : A → Prop)
    (observance : A)
    (proximate : measuresFood observance)
    (gregory : offeredToGod observance)
    (species : ∀ a, measuresFood a → actOfAbstinence a) :
    actOfAbstinence observance ∧ offeredToGod observance := Aquinas.FastingAndItsEnds.fasting_is_attributed_to_abstinence_by_its_proximate_matter measuresFood actOfAbstinence offeredToGod observance proximate gregory species

/-- II-II.147.2, arg. 3. The objector appeals to endurance of hardship. The inference to fortitude as a special virtue needs a rule relating every difficulty to its proper object. -/
theorem the_presence_of_difficulty_assigns_a_fast_to_fortitude_only_if_every_difficulty_is_its_proper_matter
    {A : Type}
    (difficult properToFortitude : A → Prop)
    (fast : A)
    (hardship : difficult fast)
    (broadRule : ∀ a, difficult a → properToFortitude a) :
    properToFortitude fast := broadRule fast hardship

/-- II-II.147.2, s. c.. The contrary cites Isidore for the definition. The object of regulation fixes the proper habit of the act when that regulation is in accordance with the appropriate habit’s mean. -/
theorem isidores_description_in_terms_of_food_places_the_proper_act_under_the_habit_regulating_its_matter
    {A M : Type}
    (regulates : A → M → Prop)
    (properToAbstinence : A → Prop)
    (fast : A)
    (food : M)
    (isidore : regulates fast food)
    (commonMatter : ∀ a, regulates a food → properToAbstinence a) :
    properToAbstinence fast := commonMatter fast isidore

/-- II-II.147.2, ad 1. Aquinas gives two interpretations. One extends the term to avoiding harm. The second concerns the moral completeness of a literal fast. The earlier Isaian example shows how an accompanying fault can defeat that completeness. -/
theorem jeromes_extended_sense_and_the_moral_integrity_required_of_a_fast_allow_two_readings_of_his_admonition
    {A C : Type}
    (fitting fullyGood : A → Prop)
    (required hasCircumstance : A → C → Prop)
    (literalFast : A)
    (dueCircumstance : C)
    (kind : fitting literalFast)
    (needed : required literalFast dueCircumstance)
    (defect : ¬ hasCircumstance literalFast dueCircumstance)
    (integrity : ∀ a c, fullyGood a → required a c → hasCircumstance a c) :
    fitting literalFast ∧ ¬ fullyGood literalFast := isaiahs_fast_accompanied_by_quarreling_can_have_a_fitting_object_while_failing_a_required_circumstance fitting fullyGood required hasCircumstance literalFast dueCircumstance kind needed defect integrity

/-- II-II.147.2, ad 2. Aquinas permits an act to belong to a further virtue by the end it serves. The same observance may have an immediate material classification and a conjunction of further religious and moral ends. -/
theorem an_act_immediately_governed_by_abstinence_can_concurrently_serve_the_ends_of_worship_and_chastity
    {A : Type}
    (measuresFood abstinence worship chastity : A → Prop)
    (act : A)
    (proximate : measuresFood act)
    (ends : worship act ∧ chastity act)
    (virtue : ∀ a, measuresFood a → abstinence a) :
    abstinence act ∧ (worship act ∧ chastity act) := Aquinas.FastingAndItsEnds.fasting_is_attributed_to_abstinence_by_its_proximate_matter measuresFood abstinence (fun a => worship a ∧ chastity a) act proximate ends virtue

/-- II-II.147.2, ad 3. Aquinas specifies the proper difficulty of fortitude by danger to life and that of temperance by tactile pleasures. The mere experience of a difficulty in the latter domain gives an insufficient condition for membership in the former. -/
theorem a_difficulty_about_the_absence_of_tactile_pleasure_need_not_be_a_difficulty_about_an_imminent_danger_to_life
    {A : Type}
    (difficultyOfDesire dangerToLife properToFortitude : A → Prop)
    (discomfort : A)
    (matter : difficultyOfDesire discomfort)
    (distinction : ¬ dangerToLife discomfort)
    (fortitude : ∀ a, properToFortitude a → dangerToLife a) :
    ∃ a, difficultyOfDesire a ∧ ¬ properToFortitude a := ⟨discomfort,matter,fun h => distinction (fortitude discomfort h)⟩

end Aquinas.TheFastsOfIsaiahDanielAndJoelAndTheirProximateMatterDisputed
