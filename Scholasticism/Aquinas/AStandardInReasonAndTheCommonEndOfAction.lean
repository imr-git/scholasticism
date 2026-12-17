import Scholasticism.Aquinas.MoralLaw

namespace Aquinas.AStandardInReasonAndTheCommonEndOfAction

/-- I-II.90.1, arg. 1. Romans 7 names a law in the bodily members. Aquinas’s opponent combines location in an organ with reason’s independence of a bodily organ to exhibit an instance bearing the name outside that location. -/
theorem the_law_in_the_members_refutes_an_unqualified_rational_location_only_if_the_principle_and_its_presence_in_the_regulated_are_counted_alike
    {X : Type}
    (inclination : X)
    (namedLaw inMembers rationalPrinciple : X → Prop)
    (romans : namedLaw inclination ∧ inMembers inclination)
    (organ : ∀ x, inMembers x → ¬ rationalPrinciple x) :
    ∃ x, namedLaw x ∧ ¬ rationalPrinciple x := ⟨inclination,romans.1,organ inclination romans.2⟩

/-- I-II.90.1, ad 1. Aquinas distinguishes being in the measurer from participation by the measured. If a disposition answers to an ordering principle it can share the name while remaining other than the principle. -/
theorem the_measure_in_reason_and_the_inclination_in_the_measured_subject_give_two_senses_of_the_name_law
    {X : Type}
    (rule inclination : X)
    (measures : X → X → Prop)
    (isRationalStandard sharesName : X → Prop)
    (direction : measures rule inclination)
    (reason : isRationalStandard rule)
    (effect : ∀ r x, isRationalStandard r → measures r x → sharesName x)
    (bodily : ¬ isRationalStandard inclination) :
    (isRationalStandard rule ∧ sharesName inclination) ∧ rule ≠ inclination ∧ ¬ (∀ x, sharesName x → isRationalStandard x) := by
  have n := effect rule inclination reason direction
  exact ⟨⟨reason,n⟩,fun e => bodily (e ▸ reason),fun all => bodily (all inclination n)⟩

/-- I-II.90.1, arg. 2. The argument first rules out identity with the rational power and intellectual virtue. Sleep excludes identity with the current act on the hypothesis that such an act ceases then. The exhaustive trichotomy is the remaining disputed premise. -/
theorem the_exhaustion_of_reason_by_power_habit_and_current_act_would_exclude_a_law_that_persists_through_sleep
    {P : Type}
    (norm : P)
    (inReason powerOfReason virtue occurrent persistsAsleep : P → Prop)
    (power : ¬ powerOfReason norm)
    (habit : ¬ virtue norm)
    (sleep : persistsAsleep norm)
    (current : ∀ x, occurrent x → ¬ persistsAsleep x)
    (cases : ∀ x, inReason x → powerOfReason x ∨ virtue x ∨ occurrent x) :
    ¬ inReason norm := by
  intro h
  rcases cases norm h with p | h | a
  · exact power p
  · exact habit h
  · exact current norm a sleep

/-- I-II.90.1, ad 2. The act of reasoning differs from the proposition it constitutes, as building differs from the building made. A norm framed by practical reason can be retained habitually through a period without actual consideration. -/
theorem a_universal_practical_proposition_can_be_held_while_its_current_consideration_ceases
    {Q T : Type}
    (norm : Q)
    (waking sleep : T)
    (practical universal : Q → Prop)
    (considers retains : T → Q → Prop)
    (availableRule : T → Q → Prop)
    (product : practical norm ∧ universal norm)
    (wakingAct : considers waking norm)
    (resting : retains sleep norm ∧ ¬ considers sleep norm)
    (rule : ∀ t q, practical q → universal q → retains t q → availableRule t q) :
    (considers waking norm ∧ availableRule sleep norm ∧ ¬ considers sleep norm) ∧ ¬ (∀ t q, availableRule t q → considers t q) := by
  have h := rule sleep norm product.1 product.2 resting.1
  exact ⟨⟨wakingAct,h,resting.2⟩,fun all => resting.2 (all sleep norm h)⟩

/-- I-II.90.1, arg. 3. The objector appeals to will as moving to exercise and to the jurist’s maxim on the prince’s pleasure. The inference to an exclusively volitional law adds that no mover of acts belongs to reason. -/
theorem the_inference_from_moving_subjects_to_will_alone_requires_the_exclusion_of_any_rational_moving_principle
    {A : Type}
    (directive : A)
    (law moves belongsToWill rational : A → Prop)
    (ordinance : law directive)
    (effect : ∀ a, law a → moves a)
    (motion : ∀ a, moves a → belongsToWill a)
    (exclusion : ∀ a, belongsToWill a → ¬ rational a) :
    belongsToWill directive ∧ ¬ rational directive := by
  have h := motion directive (effect directive ordinance)
  exact ⟨h,exclusion directive h⟩

/-- I-II.90.1, ad 3. I–II.17.1 locates rational direction and a prior willing in the same command. Aquinas now requires rational regulation for legal force and applies it to the jurist’s qualified maxim. -/
theorem the_motive_force_of_the_princes_will_cannot_supply_the_rational_direction_missing_from_an_arbitrary_decree
    {A : Type}
    (directive caprice : A)
    (command orders moves rational presupposesWill princelyWilling legal : A → Prop)
    (character : ∀ x, command x → orders x ∧ moves x)
    (reason : ∀ x, orders x → rational x)
    (exercise : ∀ x, moves x → presupposesWill x)
    (act : command directive)
    (arbitrary : princelyWilling caprice ∧ ¬ rational caprice)
    (limit : ∀ x, legal x → rational x) :
    (rational directive ∧ presupposesWill directive) ∧ (princelyWilling caprice ∧ ¬ legal caprice) ∧ ¬ (∀ x, princelyWilling x → legal x) := by
  have source := Aquinas.MoralCommand.command_as_rational_motion command orders moves rational presupposesWill directive character reason exercise act
  have h := fun l => arbitrary.2 (limit caprice l)
  exact ⟨source,⟨arbitrary.1,h⟩,fun all => h (all caprice arbitrary.1)⟩

/-- I-II.90.1, s. c.. A prohibition as well as a positive prescription orders action. Aquinas invokes the rational character of command for both kinds of legal direction. -/
theorem the_power_to_prescribe_or_prohibit_as_an_exercise_of_command_grounds_the_attribution_of_law_to_reason
    {A : Type}
    (norm : A)
    (prescribes prohibits command rational : A → Prop)
    (forms : prescribes norm ∨ prohibits norm)
    (positive : ∀ a, prescribes a → command a)
    (negative : ∀ a, prohibits a → command a)
    (ordering : ∀ a, command a → rational a) :
    command norm ∧ rational norm := by
  have h := forms.elim (positive norm) (negative norm)
  exact ⟨h,ordering norm h⟩

/-- I-II.90.2, arg. 1. The objection begins with a particular precept and its immediate good, then treats that object as excluding the common good of the law. -/
theorem a_command_about_a_particular_good_excludes_a_common_end_only_if_nearer_and_further_ends_are_mutually_exclusive
    {N : Type}
    (precept : N)
    (directsParticular directsCommon : N → Prop)
    (case : directsParticular precept)
    (exclusion : ∀ n, directsParticular n → ¬ directsCommon n) :
    ∃ n, directsParticular n ∧ ¬ directsCommon n := ⟨precept,case,exclusion precept case⟩

/-- I-II.90.2, ad 1. Aquinas treats a precept as application of a law to someone or something regulated. In particular the immediate end remains singular while standing under the end of the general ordinance. -/
theorem applying_a_law_to_a_singular_end_can_order_that_end_to_the_common_good
    {N E : Type}
    (law precept : N)
    (nearer common : E)
    (governs aimsAt : N → E → Prop)
    (applies : N → N → Prop)
    (orderedTo : E → E → Prop)
    (particular : aimsAt precept nearer)
    (application : applies precept law)
    (commonEnd : governs law common)
    (subordination : ∀ n r x y, applies n r → aimsAt n x → governs r y → orderedTo x y) :
    aimsAt precept nearer ∧ orderedTo nearer common := ⟨particular,subordination precept law nearer common application particular commonEnd⟩

/-- I-II.90.2, arg. 2. The objector passes from the particularity of the action directed to the particularity of the end of the directive. The transfer from act to end is the issue. -/
theorem direction_to_a_particular_deed_yields_a_particular_end_under_the_identification_of_acts_with_their_ends
    {N A : Type}
    (ordinance : N)
    (deed : A)
    (directs : N → A → Prop)
    (particular : A → Prop)
    (onlyPrivateEnd : N → Prop)
    (application : directs ordinance deed)
    (action : particular deed)
    (transfer : ∀ n a, directs n a → particular a → onlyPrivateEnd n) :
    onlyPrivateEnd ordinance := transfer ordinance deed application action

/-- I-II.90.2, ad 2. The common good is common by final causality. Different particular acts aiming at it can differ in species, so the unity pertinent to Aquinas’s reply is the unity of an end. -/
theorem two_actions_of_different_kinds_can_share_one_end_without_sharing_a_species
    {A K E : Type}
    (one other : A)
    (civic : E)
    (species : A → K)
    (endOf : A → E)
    (actions : species one ≠ species other)
    (ends : endOf one = civic ∧ endOf other = civic) :
    (endOf one = endOf other ∧ species one ≠ species other) ∧ ¬ (∀ a b, endOf a = endOf b → species a = species b) := by
  have same := ends.1.trans ends.2.symm
  exact ⟨⟨same,actions⟩,fun all => actions (all one other same)⟩

/-- I-II.90.2, arg. 3. Isidore conditionally connects reason and law. The objection takes the needed reason to be present even in an act directed solely to private good. -/
theorem the_isidorian_maxim_produces_a_private_law_if_any_rationally_defensible_private_act_fulfils_its_antecedent
    {N : Type}
    (privateRule : N)
    (reasonable legal privateOnly : N → Prop)
    (case : reasonable privateRule ∧ privateOnly privateRule)
    (maxim : ∀ n, reasonable n → legal n) :
    ∃ n, legal n ∧ privateOnly n := ⟨privateRule,maxim privateRule case.1,case.2⟩

/-- I-II.90.2, ad 3. Aquinas draws an analogy between resolving speculative conclusions to principles and ordaining practical directives to an ultimate end. The common good specifies that end for law. -/
theorem the_resolution_of_a_practical_standard_to_its_first_end_explains_which_sense_of_reason_can_confer_legal_character
    {D E : Type}
    (directive : D)
    (endOf : D → E)
    (common : E)
    (firmlyGrounded : D → Prop)
    (leadsTo : E → E → Prop)
    (hasLegalCharacter : D → Prop)
    (settled : firmlyGrounded directive)
    (principles : ∀ d, firmlyGrounded d → leadsTo (endOf d) common)
    (legalMeasure : ∀ d, firmlyGrounded d → leadsTo (endOf d) common → hasLegalCharacter d) :
    leadsTo (endOf directive) common ∧ hasLegalCharacter directive := by
  have finality :=  principles directive settled
  exact ⟨finality,legalMeasure directive settled finality⟩

/-- I-II.90.2, s. c.. Isidore’s description of good law is read by Aquinas as a criterion concerning its final purpose. A measure exclusively for private advantage fails the common-utility condition. -/
theorem isidores_condition_of_common_civic_utility_excludes_a_rule_framed_solely_for_private_advantage
    {N : Type}
    (measure : N)
    (properLaw publicUtility privateOnly : N → Prop)
    (isidore : ∀ n, properLaw n → publicUtility n)
    (exclusive : ∀ n, privateOnly n → ¬ publicUtility n)
    (purpose : privateOnly measure) :
    ¬ properLaw measure := fun law => exclusive measure purpose (isidore measure law)

end Aquinas.AStandardInReasonAndTheCommonEndOfAction
