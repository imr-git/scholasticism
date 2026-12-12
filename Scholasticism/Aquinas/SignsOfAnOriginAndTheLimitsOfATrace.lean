import Scholasticism.Lombard.CreatedVestigeArguments
import Scholasticism.Aquinas.CommonCreativePowerAndTheOrderOfThePersons

namespace Aquinas.Prima

/-- ST I. 45.7, arg. 1 How much can be learned from a trace. -/
theorem the_inability_to_discover_the_personal_trinity_excludes_a_trace_only_on_a_universal_rule_of_discovery
    (Person : Type)
    (observer : Person)
    (seesTrace taught inspired sufficient : Person → Prop)
    (observes : seesTrace observer)
    (uncatechized : ¬ taught observer)
    (unaided : ¬ inspired observer)
    (necessity : ∀ a, sufficient a → taught a ∨ inspired a)
    : (∃ a, seesTrace a ∧ ¬ sufficient a) ∧ ¬ (∀ a, seesTrace a → sufficient a) := by
  obtain ⟨a,trace,limit⟩ := Lombard.recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge observer seesTrace taught inspired sufficient observes uncatechized unaided necessity
  exact ⟨⟨a,trace,limit⟩,fun rule => limit (rule _ trace)⟩

/-- ST I. 45.7, arg. 2 The proposed regress of traces. -/
theorem applying_the_trace_requirement_to_every_feature_generates_a_series_with_no_last_required_level
    (Kind : Type)
    (featureAt : Nat → Kind)
    (needsOwnTrace : Kind → Prop)
    (reached : Nat → Prop)
    (inheritance : ∀ n, reached n → needsOwnTrace (featureAt n))
    (anotherLevel : ∀ n, needsOwnTrace (featureAt n) → reached (n+1))
    (startingPoint : reached 0)
    : (∀ n, reached n ∧ needsOwnTrace (featureAt n)) ∧ ¬ (∃ n, reached n ∧ ¬ reached (n+1)) := by
  have chain := reifying_every_opposition_as_a_further_relation_precludes_a_last_level_of_mediation Kind featureAt needsOwnTrace reached inheritance anotherLevel startingPoint
  exact ⟨fun n => ⟨chain.1 n,inheritance _ (chain.1 n)⟩,chain.2⟩

/-- ST I. 45.7, arg. 3 The effect and the common cause. -/
theorem restricting_representation_to_the_common_causal_power_excludes_every_proper_personal_relation
    (Kind : Type)
    (relation : Kind)
    (represented commonPersonalPower : Kind → Prop)
    (exclusiveRule : ∀ x, represented x → commonPersonalPower x)
    (personal : ¬ commonPersonalPower relation)
    : ¬ represented relation ∧ ¬ (represented relation ∧ ¬ commonPersonalPower relation) := by
  have no := fun h => personal (exclusiveRule _ h)
  exact ⟨no,fun h => no h.1⟩

/-- ST I. 45.7, s. c. What Augustine’s trace looks like. -/
theorem augustines_bodily_and_mental_examples_both_exhibit_unity_form_and_order
    (Kind : Type)
    (body mind : Kind)
    (one formed ordered trace : Kind → Prop)
    (bodyCase : one body ∧ formed body ∧ ordered body)
    (soulCase : one mind ∧ formed mind ∧ ordered mind)
    (criterion : ∀ x, one x → formed x → ordered x → trace x)
    : (trace body ∧ trace mind) ∧ (∃ x, one x ∧ trace x) := by
  have b := criterion _ bodyCase.1 bodyCase.2.1 bodyCase.2.2
  exact ⟨⟨b,criterion _ soulCase.1 soulCase.2.1 soulCase.2.2⟩,⟨body,bodyCase.1,b⟩⟩

/-- ST I. 45.7, co. Smoke from fire and an image of Mercury. -/
theorem smoke_and_a_statue_separate_signifying_causal_activity_from_resembling_an_agents_form
    (Kind : Type)
    (smoke statue : Kind)
    (signifiesSource resemblesForm trace image : Kind → Prop)
    (fire : signifiesSource smoke ∧ ¬ resemblesForm smoke)
    (figure : resemblesForm statue)
    (traceRule : ∀ x, signifiesSource x → ¬ resemblesForm x → trace x)
    (imageRule : ∀ x, image x ↔ resemblesForm x)
    : (trace smoke ∧ ¬ image smoke) ∧ image statue ∧ ¬ (∀ x, trace x → image x) := by
  have t := traceRule _ fire.1 fire.2
  have no := fun i => fire.2 ((imageRule _).1 i)
  exact ⟨⟨t,no⟩,(imageRule _).2 figure,fun law => no (law _ t)⟩

/-- ST I. 45.7, co. Conditions of image and trace. -/
theorem a_rational_creature_can_bear_an_image_through_conceived_word_and_proceeding_love_while_a_nonrational_bearer_retains_a_trace
    (Person : Type)
    (mind stone : Person)
    (creature word love image trace : Person → Prop)
    (subjects : creature mind ∧ creature stone)
    (mindActs : word mind ∧ love mind)
    (stoneLimit : ¬ word stone)
    (imaging : ∀ x, image x ↔ word x ∧ love x)
    (tracing : ∀ x, creature x → trace x)
    : (image mind ∧ trace mind) ∧ (trace stone ∧ ¬ image stone) ∧ ¬ (∀ x, trace x → image x) := by
  have no := fun i => stoneLimit ((imaging _).1 i).1
  have stoneTrace := tracing _ subjects.2
  exact ⟨⟨(imaging _).2 mindActs,tracing _ subjects.1⟩,⟨stoneTrace,no⟩,fun all => no (all _ stoneTrace)⟩

/-- ST I. 45.7, co. Measure, number and weight. -/
theorem measure_number_and_weight_index_three_different_respects_of_a_single_ordered_thing
    (Kind : Type)
    (measure number weight substance species order source word love : Kind)
    (createdAspect personalReference : Kind → Kind)
    (wisdom : (createdAspect measure = substance ∧ createdAspect number = species) ∧ createdAspect weight = order)
    (interpretation : (personalReference substance = source ∧ personalReference species = word) ∧ personalReference order = love)
    : (personalReference (createdAspect measure) = source ∧ personalReference (createdAspect number) = word) ∧ personalReference (createdAspect weight) = love := ⟨⟨(congrArg personalReference wisdom.1.1).trans interpretation.1.1,(congrArg personalReference wisdom.1.2).trans interpretation.1.2⟩,(congrArg personalReference wisdom.2).trans interpretation.2⟩

/-- ST I. 45.7, co. A third wording in Augustine. -/
theorem agreement_among_a_things_parts_and_order_to_another_are_distinct_ways_of_reading_suitability
    (Kind : Type)
    (harmony direction : Kind)
    (agreementOfParts ordered : Kind → Prop)
    (internalCase : agreementOfParts harmony)
    (broad : ∀ r, agreementOfParts r → ordered r)
    (externalCase : ordered direction ∧ ¬ agreementOfParts direction)
    : (ordered harmony ∧ ordered direction) ∧ ¬ (∀ r, ordered r → agreementOfParts r) := ⟨⟨broad _ internalCase,externalCase.1⟩,fun converse => externalCase.2 (converse _ externalCase.1)⟩

/-- ST I. 45.7, co. The logical scope of the threefold cause. -/
theorem three_distinct_explanatory_respects_do_not_by_counting_alone_supply_three_distinct_bearers
    (Kind Person : Type)
    (being form order : Kind)
    (commonSource : Person)
    (bearer : Kind → Person)
    (distinction : being ≠ form ∧ form ≠ order)
    (oneSource : ∀ r, bearer r = commonSource)
    : (being ≠ form ∧ bearer being = bearer form) ∧ (bearer form = bearer order ∧ ¬ (∀ x y, x ≠ y → bearer x ≠ bearer y)) := by
  have eq := (oneSource being).trans (oneSource form).symm
  exact ⟨⟨distinction.1,eq⟩,(oneSource form).trans (oneSource order).symm,fun rule => rule _ _ distinction.1 eq⟩

/-- ST I. 45.7, ad 1 Reading a sign under revealed distinctions. -/
theorem what_a_trace_illustrates_under_appropriation_need_not_be_independently_discoverable
    (Kind : Type)
    (perfection origin : Kind)
    (natural byEffects shared personal revealed : Kind → Prop)
    (illustrates : Kind → Kind → Prop)
    (route : ∀ k, natural k → byEffects k)
    (cause : ∀ k, byEffects k → shared k)
    (exclusive : ∀ k, personal k → ¬ shared k)
    (sample : natural perfection ∧ personal origin)
    (faith : revealed origin)
    (analogy : illustrates perfection origin)
    : (illustrates perfection origin ∧ revealed origin ∧ ¬ natural origin) ∧ ¬ (∀ x y, natural x → illustrates x y → natural y) := by
  have qualification := an_attribute_known_from_creatures_can_illustrate_a_revealed_personal_property_without_demonstrating_it Kind perfection origin natural byEffects shared personal revealed illustrates route cause exclusive sample faith analogy
  exact ⟨⟨analogy,faith,qualification.2.1⟩,qualification.2.2⟩

/-- ST I. 45.7, ad 2 Where the regression stops. -/
theorem a_feature_that_grounds_the_subsistents_trace_need_not_itself_be_an_independent_subject_of_that_trace
    (Kind : Type)
    (thing quality : Kind)
    (subsists completeTrace : Kind → Prop)
    (grounds : Kind → Kind → Prop)
    (caseData : subsists thing ∧ grounds quality thing)
    (role : ¬ subsists quality)
    (complete : ∀ x, completeTrace x ↔ subsists x)
    : (completeTrace thing ∧ grounds quality thing) ∧ ¬ (∀ f b, grounds f b → completeTrace f) := ⟨⟨(complete _).2 caseData.1,caseData.2⟩,fun rule => role ((complete _).1 (rule _ _ caseData.2))⟩

/-- ST I. 45.7, ad 3 Which causal respect the trace can express. -/
theorem a_uniform_creative_power_is_compatible_with_ordered_reference_to_word_and_love
    (Kind Person : Type)
    (form order : Kind)
    (son spirit : Person)
    (efficient personalReference : Kind → Person)
    (unified : efficient form = efficient order)
    (reference : personalReference form = son ∧ personalReference order = spirit)
    (distinct : son ≠ spirit)
    : (efficient form = efficient order ∧ personalReference form ≠ personalReference order) ∧ ¬ (∀ x y, efficient x = efficient y → personalReference x = personalReference y) := by
  have different : personalReference form ≠ personalReference order := fun e => distinct (reference.1.symm.trans (e.trans reference.2))
  exact ⟨⟨unified,different⟩,fun uniform => different (uniform _ _ unified)⟩

end Aquinas.Prima
