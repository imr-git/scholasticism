import Scholasticism.Aquinas.BeingIntelligibilityAndTheOrderOfDesire

namespace Aquinas.Prima

/-- ST I. 16.5, arg. 1 The objection from simplicity. -/
theorem a_requirement_of_discursive_composition_would_preclude_truth_in_the_simple_divine_act
    (Kind : Type)
    (divineAct : Kind)
    (hasTruth joinsParts : Kind → Prop)
    (simplicity : ¬ joinsParts divineAct)
    (restriction : ∀ x, hasTruth x → joinsParts x)
    : ¬ hasTruth divineAct := fun h => simplicity (restriction _ h)

/-- ST I. 16.5, arg. 2 Must truth have an origin it resembles?. -/
theorem an_essential_requirement_of_an_external_principle_would_exclude_the_first_principle_from_truth
    (Kind : Type)
    (divineEssence : Kind)
    (isTrue : Kind → Prop)
    (originatesFrom : Kind → Kind → Prop)
    (unoriginated : ∀ y, ¬ originatesFrom divineEssence y)
    (restriction : ∀ x, isTrue x → (∃ y, originatesFrom x y))
    : ¬ isTrue divineEssence := fun h => let ⟨y,f⟩ := restriction _ h; unoriginated _ f

/-- ST I. 16.5, arg. 3 The true report of a sin. -/
theorem transferring_the_source_of_a_true_report_to_the_fault_it_reports_produces_the_objection
    (Person Kind : Type)
    (report : Person)
    (fault : Kind)
    (trueReport fromGod : Person → Prop)
    (divineFaultCause : Kind → Prop)
    (reports : Person → Kind → Prop)
    (caseReport : trueReport report ∧ reports report fault)
    (source : ∀ p, trueReport p → fromGod p)
    (transfer : ∀ p d, fromGod p → reports p d → divineFaultCause d)
    : divineFaultCause fault := transfer _ _ (source _ caseReport.1) caseReport.2

/-- ST I. 16.5, s. c. The speaker in John 14. -/
theorem jesus_self_identification_as_truth_grounds_the_predication_for_the_divine_word
    (Person : Type)
    (speaker word : Person)
    (isWay isTruth isLife : Person → Prop)
    (speakerKnown : speaker = word)
    (revelation : isWay speaker ∧ isTruth speaker ∧ isLife speaker)
    : isWay word ∧ isTruth word ∧ isLife word := speakerKnown ▸ revelation

/-- ST I. 16.5, co. From having truth to being first truth. -/
theorem identity_of_divine_being_and_understanding_yields_one_measure_for_every_created_being_and_knower
    (Kind : Type)
    (god divineBeing understanding createdIntellect : Kind)
    (measures : Kind → Kind → Prop)
    (identity : god = divineBeing)
    (intellect : divineBeing = understanding)
    (causalScope : ∀ x, x ≠ god → measures understanding x)
    (creation : createdIntellect ≠ god)
    : god = understanding ∧ measures god createdIntellect ∧ (∀ x, x ≠ god → measures god x) := by
  have h := the_first_truth_measures_other_being Kind god divineBeing understanding measures identity intellect causalScope
  exact ⟨h.1,h.2 _ creation,h.2⟩

/-- ST I. 16.5, ad 1 A simple knower can know a complex claim. -/
theorem the_simple_divine_act_can_judge_the_composite_content_of_a_true_sentence
    (Person Kind : Type)
    (assertion : Kind)
    (fact : Person)
    (signifies : Kind → Person → Prop)
    (represented : Person → Prop)
    (knownContent : Kind → Prop)
    (discursive : Prop)
    (reference : signifies assertion fact)
    (likeness : represented fact)
    (adequacy : ∀ p x, signifies p x → represented x → knownContent p)
    (simplicity : ¬ discursive)
    : knownContent assertion ∧ ¬ discursive := by
  obtain ⟨_,_,_,h⟩ := representation_of_the_reality_signified_can_reach_a_statement_without_copying_its_syntax Person Kind assertion fact signifies represented knownContent reference likeness adequacy
  exact ⟨h,simplicity⟩

/-- ST I. 16.5, ad 2 Two uses of likeness to a principle. -/
theorem the_personal_origin_of_the_son_and_the_essential_agreement_of_being_with_understanding_can_coexist
    (Kind : Type)
    (son father divineBeing divineUnderstanding : Kind)
    (fromAnother : Kind → Kind → Prop)
    (generation : fromAnother son father)
    (identity : divineBeing = divineUnderstanding)
    (unoriginated : ∀ x, ¬ fromAnother divineBeing x)
    : fromAnother son father ∧ ¬ (divineBeing ≠ divineUnderstanding) ∧ ¬ fromAnother divineBeing divineBeing := ⟨generation,fun h => h identity,unoriginated _⟩

/-- ST I. 16.5, ad 3 The source of an apprehension and the defect it concerns. -/
theorem the_truth_of_a_judgment_about_a_fault_does_not_make_the_fault_divinely_caused
    (Person Kind : Type)
    (actOfKnowing : Person)
    (defect : Kind)
    (apprehended divinelyCausedAct : Person → Prop)
    (signifies : Person → Kind → Prop)
    (divinelyCausedDefect : Kind → Prop)
    (act : apprehended actOfKnowing ∧ signifies actOfKnowing defect)
    (source : ∀ a, apprehended a → divinelyCausedAct a)
    (privation : ¬ divinelyCausedDefect defect)
    : divinelyCausedAct actOfKnowing ∧ ¬ (∀ a d, divinelyCausedAct a → signifies a d → divinelyCausedDefect d) := by
  have h := source _ act.1
  exact ⟨h,fun transfer => privation (transfer _ _ h act.2)⟩

/-- ST I. 16.6, arg. 1 The measure by which a mind judges. -/
theorem placing_every_truth_above_the_human_mind_would_identify_every_truth_with_god
    (Kind : Type)
    (god : Kind)
    (aTruth aboveMind : Kind → Prop)
    (extension : ∀ x, aTruth x → aboveMind x)
    (exclusivity : ∀ x, aboveMind x → x = god)
    : ∀ x, aTruth x → x = god := fun x h => exclusivity _ (extension _ h)

/-- ST I. 16.6, arg. 1 Evodius’s more qualified concession. -/
theorem augustines_dilemma_establishes_a_divine_reality_before_equating_every_truth_with_it
    (Kind : Type)
    (truthStandard : Kind)
    (above : Kind → Kind → Prop)
    (isGod : Kind → Prop)
    (cases : (∃ x, above x truthStandard ∧ isGod x) ∨ isGod truthStandard)
    : ∃ x, isGod x := cases.elim (fun ⟨x,_,h⟩ => ⟨x,h⟩) (fun h => ⟨truthStandard,h⟩)

/-- ST I. 16.6, arg. 2 Anselm’s analogy with time. -/
theorem the_time_analogy_gives_one_standard_for_concurrent_objects_only_under_a_parallel_for_truth
    (Person Kind : Type)
    (first second : Person)
    (atTime measuredByTruth : Person → Kind)
    (now : Kind)
    (simultaneous : atTime first = now ∧ atTime second = now)
    (analogy : ∀ x y, atTime x = atTime y → measuredByTruth x = measuredByTruth y)
    : measuredByTruth first = measuredByTruth second := analogy _ _ (simultaneous.1.trans simultaneous.2.symm)

/-- ST I. 16.6, s. c. The Latin and Hebrew readings of the psalm. -/
theorem the_plural_truths_reading_of_the_psalm_supplies_a_distinction_among_human_truths
    (Kind : Type)
    (earlier later : Kind → Prop)
    (decline : (∃ x, earlier x ∧ ¬ later x) ∧ (∃ x, later x ∧ earlier x))
    : ∃ x y, x ≠ y ∧ earlier x ∧ earlier y := by
  obtain ⟨⟨x,hx,gone⟩,⟨y,hy,ey⟩⟩ := decline
  exact ⟨x,y,fun e => gone (e ▸ hy),hx,ey⟩

/-- ST I. 16.6, co. How analogy differs from sharing one genus. -/
theorem a_remedy_and_a_diagnostic_sign_depend_on_one_health_in_different_ways
    (Kind : Type)
    (animal medicine urine : Kind)
    (bearsHealth : Kind → Prop)
    (causesHealth signalsHealth : Kind → Kind → Prop)
    (subjectHealth : bearsHealth animal)
    (remedy : causesHealth medicine animal ∧ ¬ bearsHealth medicine)
    (sign : signalsHealth urine animal ∧ ¬ bearsHealth urine)
    : (∃ x, causesHealth x animal ∧ ¬ bearsHealth x) ∧ (∃ y, signalsHealth y animal ∧ ¬ bearsHealth y) ∧ bearsHealth animal := ⟨⟨medicine,remedy⟩,⟨urine,sign⟩,subjectHealth⟩

/-- ST I. 16.6, co. Lombard’s gloss and Augustine’s mirrors. -/
theorem one_face_can_ground_distinct_reflections_as_one_divine_measure_grounds_many_judgments
    (Person Kind : Type)
    (face : Kind)
    (first second : Person)
    (mirrorOf : Person → Kind)
    (reflects : Person → Kind → Prop)
    (image : Person → Prop)
    (mirrors : mirrorOf first ≠ mirrorOf second)
    (images : image first ∧ image second)
    (common : ∀ x, image x → reflects x face)
    : first ≠ second ∧ reflects first face ∧ reflects second face := by
  have distinct : first ≠ second := fun e => mirrors (congrArg mirrorOf e)
  exact many_created_judgments_one_divine_measure Person Kind face first second reflects image distinct images common

/-- ST I. 16.6, co. Many natural forms, one originating intellect. -/
theorem several_forms_can_depend_for_their_truth_on_one_intellectual_measure
    (Person Kind : Type)
    (first second : Person)
    (sourceForm measureFor : Person → Kind)
    (divineMeasure : Kind)
    (forms : sourceForm first ≠ sourceForm second)
    (standard : ∀ x, measureFor x = divineMeasure)
    : sourceForm first ≠ sourceForm second ∧ measureFor first = measureFor second := ⟨forms,(standard _).trans (standard _).symm⟩

/-- ST I. 16.6, ad 1 What it means for a truth to be greater than a mind. -/
theorem an_acquired_perfection_can_exceed_a_minds_previous_condition_without_being_a_higher_substance
    (Kind : Type)
    (insight god : Kind)
    (perfectsMind subsisting superiorSimply : Kind → Prop)
    (learning : perfectsMind insight ∧ ¬ subsisting insight)
    (exclusive : ∀ x, subsisting x → superiorSimply x → x = god)
    : (∀ x, subsisting x → superiorSimply x → x = god) ∧ ¬ (∀ x, perfectsMind x → subsisting x) := ⟨exclusive,fun h => learning.2 (h _ learning.1)⟩

/-- ST I. 16.6, ad 2 The respect in which Anselm’s analogy holds. -/
theorem the_anselmian_time_analogy_applies_to_the_measure_of_things
    (Person Kind : Type)
    (first second : Person)
    (measure : Person → Kind)
    (divineMeasure : Kind)
    (distinct : first ≠ second)
    (standard : ∀ x, measure x = divineMeasure)
    : first ≠ second ∧ measure first = measure second := ⟨distinct,(standard _).trans (standard _).symm⟩

end Aquinas.Prima
