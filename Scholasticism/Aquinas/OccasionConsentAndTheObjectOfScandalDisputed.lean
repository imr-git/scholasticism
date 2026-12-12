import Scholasticism.Aquinas.CivilAndEcclesialUnityDisputed
import Scholasticism.Aquinas.CharityAndScandal
import Scholasticism.Lombard.Providence

namespace Aquinas.OccasionConsentAndTheObjectOfScandalDisputed

/-- II-II.43.1, arg. 1. Augustine includes disordered inward desire among sins. The objection takes omission of inward desire from the definition of scandal as a defect, assuming this mode of sin also occurs as scandal. -/
theorem the_objection_from_augustines_broader_definition_of_sin_requires_every_mode_of_a_genus_to_occur_in_the_species
    {A : Type}
    (inwardOnly outward strictScandal : A → Prop)
    (thought : A)
    (inward : inwardOnly thought)
    (extension : strictScandal thought)
    (hidden : ∀ a, inwardOnly a → ¬ outward a) :
    ¬ (∀ a, strictScandal a → outward a) := fun h => hidden thought inward (h thought extension)

/-- II-II.43.1, arg. 2. The objection reads less right comparatively. If one virtuous act can surpass another, at least one virtuous act is less right in this comparative sense. -/
theorem taking_less_upright_as_strictly_below_the_best_would_include_genuinely_virtuous_acts_in_that_description
    {A : Type}
    (virtuous : A → Prop)
    (moreUpright : A → A → Prop)
    (better lesser : A)
    (lesserVirtue : virtuous lesser)
    (comparison : moreUpright better lesser) :
    ∃ a, virtuous a ∧ (∃ b, moreUpright b a) := ⟨lesser, lesserVirtue, better, comparison⟩

/-- II-II.43.1, arg. 3. The objector takes an occasion as an accidental cause and excludes what is merely accidental from the account of a species. -/
theorem the_objection_to_occasion_in_the_definition_depends_on_equating_every_occasion_with_an_accident_of_its_subject
    {F : Type}
    (accidental canSpecify : F → Prop)
    (occasion : F)
    (assumption : accidental occasion)
    (definitionRule : ∀ f, accidental f → ¬ canSpecify f) :
    ¬ canSpecify occasion := fun h => definitionRule occasion assumption h

/-- II-II.43.1, arg. 4. The objection points to the indeterminacy of accidental causation. Its unrestricted conclusion depends on passing from a recipient’s use of an occasion to a fault in the actor. -/
theorem allowing_any_deed_to_be_taken_as_an_occasion_would_count_every_deed_only_if_taking_implied_giving
    {A : Type}
    (canBeTaken culpablyGives : A → Prop)
    (accidentalUse : ∀ a, canBeTaken a)
    (transfer : ∀ a, canBeTaken a → culpablyGives a) :
    ∀ a, culpablyGives a := fun a => transfer a (accidentalUse a)

/-- II-II.43.1, arg. 5. The objection appeals to Paul’s distinct words for offense, scandal and weakness against equating the referent of every term under one description. -/
theorem the_argument_from_romans_fourteen_questions_a_definition_that_identifies_three_terms_in_the_enumeration
    {A : Type}
    (offended scandalized : A → Prop)
    (response : A)
    (distinctUse : offended response)
    (noScandalOnReading : ¬ scandalized response) :
    ¬ (∀ a, offended a ↔ scandalized a) := fun h => noScandalOnReading ((h response).mp distinctUse)

/-- II-II.43.1, s. c.. Jerome’s reading of Matthew 15 supplies an account in terms of an outward word or deed giving occasion. An instance of such an obstacle fits the stated description. -/
theorem jeromes_reading_of_matthew_places_a_word_or_deed_between_the_other_person_and_a_possible_fall
    {A : Type}
    (wordOrDeed givesOccasion fitsJerome : A → Prop)
    (obstacle : A)
    (outward : wordOrDeed obstacle)
    (occasion : givesOccasion obstacle)
    (gloss : ∀ a, wordOrDeed a → givesOccasion a → fitsJerome a) :
    fitsJerome obstacle := gloss obstacle outward occasion

/-- II-II.43.1, ad 1. Aquinas distinguishes the possibility of inward fault from the requirement of being presented to another as an obstacle or example. -/
theorem an_unexpressed_thought_cannot_function_as_an_outward_example_to_another
    {A : Type}
    (unexpressed perceptibleToOther givesExample : A → Prop)
    (thought : A)
    (hidden : unexpressed thought)
    (privacy : ∀ a, unexpressed a → ¬ perceptibleToOther a)
    (presentation : ∀ a, givesExample a → perceptibleToOther a) :
    ¬ givesExample thought := fun h => privacy thought hidden (presentation thought h)

/-- II-II.43.1, ad 2. The reply reads less right as actual or apparent moral defect, exemplified by the apparent meaning of a meal at an idol’s table. A lesser but fitting act does not satisfy that condition merely by comparison. -/
theorem a_normative_defect_and_a_lower_rank_among_upright_acts_are_logically_different
    {A : Type}
    (surpassed hasAppearanceOfWrong intrinsicallyWrong lessRightHere : A → Prop)
    (goodAct : A)
    (ranking : surpassed goodAct)
    (fitting : ¬ intrinsicallyWrong goodAct)
    (appearance : ¬ hasAppearanceOfWrong goodAct)
    (criterion : ∀ a, lessRightHere a → intrinsicallyWrong a ∨ hasAppearanceOfWrong a) :
    surpassed goodAct ∧ ¬ lessRightHere goodAct := ⟨ranking, fun h => (criterion goodAct h).elim fitting appearance⟩

/-- II-II.43.1, ad 3. Only the recipient’s own will is sufficient for the spiritual fall under discussion. The earlier stumbling-block argument yields a counterexample to sufficient external causation. -/
theorem another_persons_outward_example_can_supply_an_occasion_without_determining_the_response_of_the_will
    {A : Type}
    (givesOccasion actualFall : A → Prop)
    (exampleToOther : A)
    (exampleGiven : givesOccasion exampleToOther)
    (resistance : ¬ actualFall exampleToOther) :
    ¬ (∀ a, givesOccasion a → actualFall a) := Aquinas.CharityAndScandal.a_stumbling_block_provides_an_occasion_without_necessitating_a_fall givesOccasion actualFall exampleToOther exampleGiven resistance

inductive Reception where
  | followsInducement | resistsInducement | enviesUprightDeed
  deriving DecidableEq

def activeAndPassive : Reception → Bool × Bool
  | .followsInducement => (true, true)
  | .resistsInducement => (true, false)
  | .enviesUprightDeed => (false, true)

/-- II-II.43.1, ad 4. Aquinas names an inducement followed, an inducement resisted, and envy arising over a neighbor’s upright deed. Their truth table exhibits joint occurrence and each one-sided combination of active and passive scandal. -/
theorem the_three_cases_named_in_the_reply_separate_active_and_passive_scandal_in_both_directions :
    (∃ r, activeAndPassive r = (true, true)) ∧
    ¬ (∀ r, (activeAndPassive r).1 = true → (activeAndPassive r).2 = true) ∧
    ¬ (∀ r, (activeAndPassive r).2 = true → (activeAndPassive r).1 = true) := by
  refine ⟨⟨.followsInducement, rfl⟩, ?_, ?_⟩
  · intro all
    have impossible := all .resistsInducement rfl
    contradiction
  · intro all
    have impossible := all .enviesUprightDeed rfl
    contradiction

/-- II-II.43.1, ad 5. Aquinas treats weakness as susceptibility and offense as indignation, allowing the latter to occur without an actual fall. The proof isolates that distinction in Romans 14. -/
theorem indignation_at_anothers_fault_can_occur_without_the_spiritual_fall_at_issue_in_scandal
    {A : Type}
    (indignant actualFall strictScandal : A → Prop)
    (response : A)
    (offense : indignant response)
    (noFall : ¬ actualFall response)
    (criterion : ∀ a, strictScandal a → actualFall a) :
    ∃ a, indignant a ∧ ¬ strictScandal a := ⟨response, offense, fun h => noFall (criterion response h)⟩

/-- II-II.43.2, arg. 1. The objector reads Matthew 18 as asserting necessity without qualification, sets this against voluntariness, and invokes the voluntary character of sin. -/
theorem the_objection_from_matthews_necessity_requires_absolute_necessitation_to_exclude_the_voluntary
    {A : Type}
    (necessitated voluntary fault : A → Prop)
    (event : A)
    (matthewReading : necessitated event)
    (incompatibility : ∀ a, necessitated a → ¬ voluntary a)
    (moralAct : ∀ a, fault a → voluntary a) :
    ¬ fault event := fun h => incompatibility event matthewReading (moralAct event h)

/-- II-II.43.2, arg. 2. Jerome ascribes Peter’s protest to affection for Christ. The objection treats the use of scandal in Matthew 16 as univocal with the specific fault. -/
theorem the_objection_from_peters_concern_treats_every_use_of_scandal_as_the_same_culpable_kind
    {A : Type}
    (movedByAffection calledScandal sinful : A → Prop)
    (protest : A)
    (jerome : movedByAffection protest)
    (matthew : calledScandal protest)
    (proposedReading : ∀ a, movedByAffection a → ¬ sinful a) :
    ∃ a, calledScandal a ∧ ¬ sinful a := ⟨protest, matthew, proposedReading protest jerome⟩

/-- II-II.43.2, arg. 3. The objector distinguishes physical impact from actually falling and uses the difference against an unrestricted equation between the two. -/
theorem the_physical_analogy_allows_a_stumble_without_a_fall
    {A : Type}
    (stumbles falls : A → Prop)
    (footsteps : A)
    (impact : stumbles footsteps)
    (recovery : ¬ falls footsteps) :
    ¬ (∀ a, stumbles a → falls a) := fun h => recovery (h footsteps impact)

/-- II-II.43.2, s. c.. The opposing argument appeals to the definition as less right and makes defective rectitude the mark of fault in the act. -/
theorem the_opposing_argument_reasons_from_defective_rectitude_to_the_fault_of_scandal
    {A : Type}
    (scandal hasDefect sinful : A → Prop)
    (definition : ∀ a, scandal a → hasDefect a)
    (criterion : ∀ a, hasDefect a → sinful a) :
    ∀ a, scandal a → sinful a := fun a h => criterion a (definition a h)

/-- II-II.43.2, ad 1. Aquinas offers conditional necessity as one reading of Matthew 18. The earlier argument on knowledge in Lombard supplies actual occurrence and an alternative in which both occurrence and corresponding foreknowledge are absent. -/
theorem the_foreknown_occurrence_in_matthew_eighteen_does_not_remove_the_contingency_of_the_event_across_alternatives
    {W : Type}
    (foreknown occurs : W → Prop)
    (actual : W)
    (infallibility : ∀ w, foreknown w → occurs w)
    (actualKnowledge : foreknown actual)
    (contingency : ∃ w, ¬ occurs w) :
    occurs actual ∧ (∃ w, ¬ occurs w ∧ ¬ foreknown w) := Lombard.foreknowledge_is_infallible_in_each_circumstance actual foreknown occurs infallibility actualKnowledge contingency

/-- II-II.43.2, ad 2. Aquinas takes the word in Matthew 16 broadly as an impediment because Peter intended to prevent the Passion, which clarifies the affection described by Jerome. -/
theorem peters_affectionate_objection_can_be_an_impediment_under_the_broader_use_of_scandal
    {A : Type}
    (motivatedByCare impedes calledScandalBroadly : A → Prop)
    (protest : A)
    (affection : motivatedByCare protest)
    (aim : impedes protest)
    (broadUse : ∀ a, impedes a → calledScandalBroadly a) :
    motivatedByCare protest ∧ calledScandalBroadly protest := ⟨affection, broadUse protest aim⟩

/-- II-II.43.2, ad 3. The reply restricts the analogy by associating a spiritual stumble with a retardation of progress and at least a venial fault. -/
theorem a_spiritual_stumble_implies_some_hindrance_even_when_it_does_not_complete_a_grave_fall
    {A : Type}
    (spiritualStumble hindersProgress someFault : A → Prop)
    (spiritualAnalogy : ∀ a, spiritualStumble a → hindersProgress a)
    (interpretation : ∀ a, hindersProgress a → someFault a) :
    ∀ a, spiritualStumble a → someFault a := fun a h => interpretation a (spiritualAnalogy a h)

/-- II-II.43.3, arg. 1. The objection treats every less-than-upright act as scandal. A common material description yields its conclusion only with that sufficiency assumption. -/
theorem the_generalization_identifies_sin_and_scandal_only_if_defective_rectitude_suffices_for_scandal
    {A : Type}
    (sin deficient scandal : A → Prop)
    (sinDefect : ∀ a, sin a → deficient a)
    (proposedConverse : ∀ a, deficient a → scandal a) :
    ∀ a, sin a → scandal a := fun a h => proposedConverse a (sinDefect a h)

/-- II-II.43.3, arg. 2. The objector invokes Aristotle’s discussion of particular injustice and assumes scandal cannot appear without another fault. -/
theorem the_argument_from_aristotles_separability_condition_needs_the_impossibility_of_scandal_apart_from_another_fault
    {V : Type}
    (distinctKind canOccurApart : V → Prop)
    (scandal : V)
    (separability : ∀ v, distinctKind v → canOccurApart v)
    (allegedInseparability : ¬ canOccurApart scandal) :
    ¬ distinctKind scandal := fun h => allegedInseparability (separability scandal h)

/-- II-II.43.3, arg. 3. The objection identifies the putative distinguishing feature as publicity and treats publicity merely as an aggravating circumstance. -/
theorem public_visibility_alone_cannot_specify_a_distinct_fault_under_the_objections_reading
    {A : Type}
    (specifiedByVisibility distinctive : A → Prop)
    (scandal : A)
    (publicityReading : specifiedByVisibility scandal)
    (mereCircumstance : ∀ a, specifiedByVisibility a → ¬ distinctive a) :
    ¬ distinctive scandal := mereCircumstance scandal publicityReading

/-- II-II.43.3, s. c.. The opposing argument takes Paul’s warning concerning one’s brother and food as identifying an opposition to a specific virtue. -/
theorem romans_fourteen_is_read_as_opposing_the_fault_in_question_to_the_requirement_of_charity
    {V : Type}
    (opposedToCharity distinctive : V → Prop)
    (offense : V)
    (paul : opposedToCharity offense)
    (specificOpposition : ∀ v, opposedToCharity v → distinctive v) :
    distinctive offense := specificOpposition offense paul

/-- II-II.43.3, ad 1. The reply locates the formal difference in the end intended, consistent with a broad range of underlying acts furnishing its matter. -/
theorem a_shared_material_occasion_leaves_the_specific_intention_of_harming_a_neighbor_underdetermined
    {A : Type}
    (occasion intendsFall : A → Prop)
    (deliberate incidental : A)
    (matter : occasion incidental)
    (target : intendsFall deliberate)
    (otherAim : ¬ intendsFall incidental) :
    deliberate ≠ incidental ∧ occasion incidental := Aquinas.CharityAndScandal.the_intended_spiritual_harm_gives_one_form_of_scandal_its_specific_object occasion intendsFall deliberate incidental matter target otherAim

/-- II-II.43.3, ad 2. The reply gives a case in which the appearance of a deed can occasion scandal although the deed in itself is innocent. -/
theorem an_act_with_an_appearance_of_wrong_can_give_scandal_even_when_its_underlying_deed_lacks_that_fault
    {A : Type}
    (givesOccasion intrinsicallyWrong : A → Prop)
    (outwardDeed : A)
    (appearance : givesOccasion outwardDeed)
    (matter : ¬ intrinsicallyWrong outwardDeed) :
    ¬ (∀ a, givesOccasion a → intrinsicallyWrong a) := fun h => matter (h outwardDeed appearance)

/-- II-II.43.3, ad 3. The reply locates the distinguishing feature in the end rather than in the fact that others witness the deed. -/
theorem publicness_does_not_suffice_for_the_specific_fault_without_the_defining_intention
    {A : Type}
    (public intendsFall scandalByIntention : A → Prop)
    (act : A)
    (visibility : public act)
    (otherEnd : ¬ intendsFall act)
    (specification : ∀ a, scandalByIntention a → intendsFall a) :
    public act ∧ ¬ scandalByIntention act := ⟨visibility, fun h => otherEnd (specification act h)⟩

end Aquinas.OccasionConsentAndTheObjectOfScandalDisputed
