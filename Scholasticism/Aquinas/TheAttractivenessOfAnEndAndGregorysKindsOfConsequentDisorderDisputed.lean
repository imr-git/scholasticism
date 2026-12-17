import Scholasticism.Aquinas.ThreeMeasuresOfGravityAndGregorysFiveMotivesForEatingDisputed

namespace Aquinas.TheAttractivenessOfAnEndAndGregorysKindsOfConsequentDisorderDisputed

/-- II-II.148.5, arg. 1. The objection treats food as ordered to nutrition and so rejects its being an organizing end. This overlooks a distinction of objects, between the material food and the satisfaction sought from it. -/
theorem foods_instrumental_order_to_nutrition_does_not_preclude_the_pleasure_of_eating_being_an_end_for_an_agent
    {G : Type}
    (isMeans soughtAsEnd : G → Prop)
    (food satisfaction : G)
    (nutrition : isMeans food)
    (attraction : soughtAsEnd satisfaction)
    (objects : food ≠ satisfaction) :
    ∃ x y, x ≠ y ∧ isMeans x ∧ soughtAsEnd y := ⟨food,satisfaction,objects,nutrition,attraction⟩

/-- II-II.148.5, arg. 2. The objector treats the chief role of a capital vice as a rank of severity and notes that gluttony is commonly venial. The inference depends on identifying two rankings. -/
theorem small_gravity_by_origin_excludes_a_capital_fault_only_if_capitality_itself_requires_maximal_gravity
    {V : Type}
    (capital grave : V → Prop)
    (appetite : V)
    (smaller : ¬ grave appetite)
    (bridge : ∀ v, capital v → grave v) :
    ¬ capital appetite := fun h => smaller (bridge appetite h)

/-- II-II.148.5, arg. 3. The objection generalizes from one capital vice concerning usefulness to one concerning the pleasant. Two distinct ends loved for their own attractions supply a case against treating all pleasant ends as one by reason of being pleasant. -/
theorem the_argument_from_the_one_heading_of_avarice_requires_all_sensory_ends_to_have_one_and_the_same_ground_of_attraction
    {G M : Type}
    (attractive : G → Prop)
    (ground : G → M)
    (first second : G)
    (goods : attractive first ∧ attractive second)
    (difference : ground first ≠ ground second) :
    ¬ (∀ x y, attractive x → attractive y → ground x = ground y) := fun h => difference (h first second goods.1 goods.2)

/-- II-II.148.5, s. c.. The contrary cites Gregory’s classification. Under the prior account of final causation, when another act is done for the end of the capital vice it takes direction from that end. -/
theorem gregorys_inclusion_among_the_capital_vices_concerns_the_ability_of_an_end_to_direct_other_failings
    {V A : Type}
    (isFor guidedBy : A → V → Prop)
    (capital : V → Prop)
    (gluttony : V)
    (furtherAct : A)
    (gregory : capital gluttony)
    (purpose : isFor furtherAct gluttony)
    (causation : ∀ x v, capital v → isFor x v → guidedBy x v) :
    guidedBy furtherAct gluttony := Aquinas.MoralCapitalVices.a_capital_vice_directs_other_faults_by_the_end isFor guidedBy capital gluttony furtherAct gregory purpose causation

/-- II-II.148.5, ad 1. The reply distinguishes preservation, the end for which food is needed, from enjoyment as the immediate target of this desire. Aquinas invokes Ecclesiastes and Augustine to explain how pleasure can operate as an end. -/
theorem the_enjoyment_of_eating_can_motivate_further_choices_even_if_the_agent_does_not_place_great_value_on_bodily_health
    {E : Type}
    (promisesPleasure widelyDesired motivatesFurtherActs : E → Prop)
    (enjoyment : E)
    (augustine : promisesPleasure enjoyment)
    (attraction : ∀ e, promisesPleasure e → widelyDesired e)
    (motive : ∀ e, widelyDesired e → motivatesFurtherActs e) :
    motivatesFurtherActs enjoyment := Aquinas.GluttonyAndMeasure.the_attraction_of_pleasure_can_make_an_end_motivate_other_faults promisesPleasure widelyDesired motivatesFurtherActs enjoyment augustine attraction motive

/-- II-II.148.5, ad 2. The reply measures capitality by the direction of attraction and gravity by departure from the due good. A case giving rise to other faults without being gravest in its own object supplies the earlier result directly. -/
theorem conversion_toward_an_attractive_end_and_aversion_from_a_good_are_different_dimensions_of_a_fault
    {A : Type}
    (occasionsOthers gravestByObject : A → Prop)
    (gluttony : A)
    (motive : occasionsOthers gluttony)
    (aversion : ¬ gravestByObject gluttony) :
    ¬ (∀ a, occasionsOthers a → gravestByObject a) := Aquinas.GluttonyAndMeasure.generating_further_faults_and_being_gravest_by_object_are_distinct occasionsOthers gravestByObject gluttony motive aversion

/-- II-II.148.5, ad 3. The reply explains the unity of instrumental goods through their reference to another. Things desired in their own right may attract through different kinds of pleasure, which is Aquinas’s basis for the separate classifications. -/
theorem a_common_instrumental_aspect_can_unite_many_useful_objects_while_two_pleasures_are_sought_under_different_aspects
    {G R : Type}
    (reasonForChoice : G → R)
    (firstMeans secondMeans firstPleasure secondPleasure : G)
    (commonInstrumental : reasonForChoice firstMeans = reasonForChoice secondMeans)
    (distinctEnjoyments : reasonForChoice firstPleasure ≠ reasonForChoice secondPleasure) :
    reasonForChoice firstMeans = reasonForChoice secondMeans ∧ firstPleasure ≠ secondPleasure := ⟨commonInstrumental,fun h => distinctEnjoyments (congrArg reasonForChoice h)⟩

/-- II-II.148.6, arg. 1. The objection cites Proverbs 2 and 14 for joy and error occurring across faults. If an effect occurs from another source too, that negates exclusivity of origin without negating its connection with the named vice. -/
theorem the_proverbs_about_joy_and_error_challenge_exclusive_causation_only_if_gregorys_assignment_claims_exclusivity
    {V E : Type}
    (occasions : V → E → Prop)
    (gluttony other : V)
    (effect : E)
    (different : other ≠ gluttony)
    (proverbs : occasions other effect)
    (gregory : occasions gluttony effect) :
    occasions gluttony effect ∧ ¬ (∀ v, occasions v effect → v = gluttony) := ⟨gregory,fun h => different (h other proverbs)⟩

/-- II-II.148.6, arg. 2. The objection considers a physical effect described by Isaiah 28 and distinguishes suffering a consequence from an act culpable in its own right. A symptom occurring without a culpable choice refutes an inference from the bare physical event to fault. -/
theorem a_physical_symptom_can_be_suffered_without_personal_fault
    {A : Type}
    (symptom culpable : A → Prop)
    (event : A)
    (physical : symptom event)
    (innocent : ¬ culpable event) :
    ¬ (∀ a, symptom a → culpable a) := fun h => innocent (h event physical)

/-- II-II.148.6, arg. 3. The objection invokes Isidore’s ascription of scurrility to lust. To infer its absence from Gregory’s list one needs the further premise that the moral genealogy allows exactly one parent. -/
theorem isidores_assignment_of_an_effect_to_another_vice_contradicts_gregory_only_if_the_effect_has_a_unique_source
    {V E : Type}
    (parentOf : V → E → Prop)
    (lust gluttony : V)
    (scurrility : E)
    (isidore : parentOf lust scurrility)
    (distinct : lust ≠ gluttony)
    (uniqueSource : ∀ x y e, parentOf x e → parentOf y e → x = y) :
    ¬ parentOf gluttony scurrility := fun h => distinct (uniqueSource lust gluttony scurrility isidore h)

inductive Consequent where
  | dullness | foolishJoy | talkativeness | scurrility | impurity
  deriving DecidableEq

inductive Aspect where
  | reasoning | appetite | speech | outwardAct | body
  deriving DecidableEq

def primaryAspect : Consequent → Aspect
  | .dullness => .reasoning
  | .foolishJoy => .appetite
  | .talkativeness => .speech
  | .scurrility => .outwardAct
  | .impurity => .body

theorem the_five_effects_gregory_names_have_a_witness_for_each_of_the_four_mental_aspects_and_the_bodily_aspect_in_aquinass_analysis : ∀ a : Aspect, ∃ d, primaryAspect d = a := by
  intro a
  cases a with
  | reasoning => exact ⟨.dullness, rfl⟩
  | appetite => exact ⟨.foolishJoy, rfl⟩
  | speech => exact ⟨.talkativeness, rfl⟩
  | outwardAct => exact ⟨.scurrility, rfl⟩
  | body => exact ⟨.impurity, rfl⟩

/-- II-II.148.6, ad 1. The reply distinguishes pleasure in an intended wrong from unsettled elation, as well as practical error from difficulty attending to a speculative object. Aquinas’s claimed connection to excess is represented conditionally on its assumed effect on attention. -/
theorem the_impairment_of_speculative_attention_distinguishes_a_particular_effect_from_error_in_practical_choice
    {A : Type}
    (absorbed impairsAttention impedesUnderstanding : A → Prop)
    (act : A)
    (excess : absorbed act)
    (historical : ∀ a, absorbed a → impairsAttention a)
    (cognitive : ∀ a, impairsAttention a → impedesUnderstanding a) :
    impedesUnderstanding act := Aquinas.GluttonyAndMeasure.excessive_absorption_can_hinder_the_clarity_of_reason absorbed impairsAttention impedesUnderstanding act excess historical cognitive

/-- II-II.148.6, ad 2. The reply addresses responsibility for a preceding deliberate excess and separately admits that a physical response may be free of fault. Its argumentative distinction concerns the subject of moral assessment. -/
theorem a_culpable_earlier_choice_giving_rise_to_a_condition_is_distinct_from_fault_in_the_bodily_response_itself
    {A : Type}
    (culpable : A → Prop)
    (occasions : A → A → Prop)
    (earlier response : A)
    (prior : culpable earlier)
    (link : occasions earlier response)
    (physical : ¬ culpable response) :
    occasions earlier response ∧ earlier ≠ response := ⟨link,fun h => physical (h ▸ prior)⟩

/-- II-II.148.6, ad 3. Aquinas distinguishes scurrility as following an act of gluttony and as expressing a will directed elsewhere. With relations indexed by act and intention, the two writers can ascribe the same behavior to different sources. -/
theorem one_effect_may_follow_a_present_act_in_one_way_and_a_further_intention_in_another
    {V E : Type}
    (fromAct fromIntention : V → E → Prop)
    (gluttony lust : V)
    (behavior : E)
    (gregory : fromAct gluttony behavior)
    (isidore : fromIntention lust behavior)
    (distinct : gluttony ≠ lust) :
    ∃ e, fromAct gluttony e ∧ fromIntention lust e ∧ gluttony ≠ lust := ⟨behavior,gregory,isidore,distinct⟩

end Aquinas.TheAttractivenessOfAnEndAndGregorysKindsOfConsequentDisorderDisputed
