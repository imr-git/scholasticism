import Scholasticism.Aquinas.DressAndIntention
import Scholasticism.Aquinas.TheSignsOfCharacterTheMeasureOfPlayAndThePerformersNeedDisputed

namespace Aquinas.TheRomanTunicTheLiturgicalVestmentAndTheWorkOfTheArtisanDisputed

/-- II-II.169.1, arg. 1. Augustine contrasts the ancient evaluation of a long sleeved tunic with a later requirement that a man of the rank being discussed wear it. The finite table proves that neither wearing nor omitting this garment satisfies both conventions, although the requirement of attending to the convention holds in both. -/
inductive RomanPeriod where
  | earlier
  | later

inductive TunicChoice where
  | wearsLongSleeves
  | omitsLongSleeves

def fitsReportedCustom : RomanPeriod → TunicChoice → Prop
  | .earlier, .omitsLongSleeves => True
  | .later, .wearsLongSleeves => True
  | _, _ => False

theorem augustines_two_roman_customs_admit_no_single_choice_of_tunic_that_fits_both :
    (∀ t, ∃ c, fitsReportedCustom t c) ∧ ¬ (∃ c, ∀ t, fitsReportedCustom t c) := by
  constructor
  · intro t
    cases t with
    | earlier => exact ⟨.omitsLongSleeves, trivial⟩
    | later => exact ⟨.wearsLongSleeves, trivial⟩
  · rintro ⟨c,h⟩
    cases c with
    | wearsLongSleeves => exact h .earlier
    | omitsLongSleeves => exact h .later

/-- II-II.169.1, arg. 2. The objection pairs costly liturgical vestments with the skins worn by the witnesses in Hebrews 11. Ostentatious neglect supplies a converse: plain dress does not always exclude a desire to be seen. Expense alone does not decide the person’s motive. -/
theorem rich_vestments_and_the_prophets_skins_do_not_measure_the_motives_for_wearing_them
    {A : Type}
    (plain seeksNotice freeOfVanity : A → Prop)
    (display : A)
    (outward : plain display)
    (motive : seeksNotice display)
    (disorder : ∀ a, seeksNotice a → ¬ freeOfVanity a) :
    ¬ (∀ a, plain a → freeOfVanity a) := Aquinas.DressAndIntention.plain_appearance_alone_does_not_exclude_vainglory plain seeksNotice freeOfVanity display outward motive disorder

/-- II-II.169.1, arg. 3. The objection searches Aristotle’s enumeration for a virtue specifically about clothing. A garment can communicate a person’s condition, making its use intelligible under truthfulness without giving dress a separately named virtue. -/
theorem the_absence_of_a_separate_named_virtue_of_dress_does_not_exclude_its_relation_to_truthfulness
    {A : Type}
    (attire expressesStatus truthConcern : A → Prop)
    (vestment : A)
    (caseOfDress : attire vestment ∧ expressesStatus vestment)
    (representation : ∀ a, expressesStatus a → truthConcern a) :
    ∃ a, attire a ∧ truthConcern a := ⟨vestment,caseOfDress.1,representation _ caseOfDress.2⟩

/-- II-II.169.1, s. c.. Ambrose commends ordinary clothing that meets a need without excessive concern for display. As with voice and gesture in the previous question, an outward instance related to honorable beauty supplies a subject for virtue. -/
theorem ambroses_rule_about_ordinary_clothes_places_an_outward_use_under_the_judgment_of_honorableness
    {A : Type}
    (outward honorable moral : A → Prop)
    (dress : A)
    (visible : outward dress)
    (decorum : honorable dress)
    (measure : ∀ a, honorable a → moral a) :
    ∃ a, outward a ∧ moral a := Aquinas.TheSignsOfCharacterTheMeasureOfPlayAndThePerformersNeedDisputed.ambroses_becoming_conduct_supplies_an_outward_case_relevant_to_moral_beauty outward honorable moral dress visible decorum measure

/-- II-II.169.1, ad 1. Aquinas locates the native aptitude in reason’s capacity to regulate choice. The earlier Roman model provides a suitable selection for each of two settings and proves that the two selections cannot be replaced by one choice serving both. -/
theorem a_common_rational_capacity_to_select_fitting_dress_does_not_require_one_garment_to_fit_all_times
    : (∀ period, ∃ choice, fitsReportedCustom period choice) ∧
      (∀ choice, ¬ (∀ period, fitsReportedCustom period choice)) := by
  obtain ⟨localChoice,noCommonChoice⟩ := augustines_two_roman_customs_admit_no_single_choice_of_tunic_that_fits_both
  exact ⟨localChoice, fun choice h => noCommonChoice ⟨choice,h⟩⟩

/-- II-II.169.1, ad 2. Aquinas distinguishes signs of an office from an individual’s attempt to take honor to himself. The prophets’ clothing can proclaim penance and costly vestments can express liturgical dignity. The case of affected neglect rules out treating plainness as a guarantee of humility. -/
theorem a_prophets_plain_dress_can_signify_penance_while_the_same_kind_of_plainness_serves_display
    {A : Type}
    (plain seeksNotice freeOfVanity signifiesPenance : A → Prop)
    (display prophet : A)
    (affected : plain display)
    (motive : seeksNotice display)
    (vanity : ∀ a, seeksNotice a → ¬ freeOfVanity a)
    (witness : plain prophet ∧ signifiesPenance prophet) :
    (∃ a, plain a ∧ signifiesPenance a) ∧ ¬ (∀ a, plain a → freeOfVanity a) := ⟨⟨prophet,witness⟩,rich_vestments_and_the_prophets_skins_do_not_measure_the_motives_for_wearing_them plain seeksNotice freeOfVanity display affected motive vanity⟩

/-- II-II.169.1, ad 3. The reply treats dress as an indication of a person’s condition. Aristotle’s virtue concerning how one presents oneself in words and deeds therefore bears on this outward action through its signifying function. -/
theorem clothing_that_bears_witness_to_a_persons_condition_can_be_appraised_as_a_sign
    {A : Type}
    (apparel represents truthConcern : A → Prop)
    (garment : A)
    (sign : apparel garment ∧ represents garment)
    (truthfulness : ∀ a, represents a → truthConcern a) :
    ∃ a, apparel a ∧ truthConcern a := the_absence_of_a_separate_named_virtue_of_dress_does_not_exclude_its_relation_to_truthfulness apparel represents truthConcern garment sign truthfulness

/-- II-II.169.2, arg. 1. The objection uses First Peter and the gloss attributed to Cyprian to infer mortal fault in every instance. The body describes a wife attending to her appearance out of regard for her husband. That case supplies a lawful possible end against the unrestricted reading. -/
theorem the_reading_of_first_peter_as_prohibiting_every_adornment_requires_an_unrestricted_scope
    {A : Type}
    (adorns fittingMaritalEnd deceptiveEnd : A → Prop)
    (garment : A)
    (apparel : adorns garment)
    (affection : fittingMaritalEnd garment)
    (sincerity : ¬ deceptiveEnd garment) :
    ∃ a, adorns a ∧ fittingMaritalEnd a ∧ ¬ deceptiveEnd a := Aquinas.DressAndIntention.desire_to_please_a_spouse_and_an_intention_to_deceive_differ adorns fittingMaritalEnd deceptiveEnd garment apparel affection sincerity

/-- II-II.169.2, arg. 2. Cyprian compares painting the face to altering another artist’s work. Aquinas treats the moral force as dependent on the intention to counterfeit. He expressly permits covering a disfigurement due to illness. A single such case blocks the extension of Cyprian’s description to every alteration. -/
theorem cyprians_condemnation_of_falsifying_the_divine_work_requires_a_further_step_to_reach_every_change_in_appearance
    {A : Type}
    (changesAppearance falsifies protectedUse : A → Prop)
    (caseOfIllness : A)
    (covering : changesAppearance caseOfIllness ∧ protectedUse caseOfIllness)
    (distinction : ∀ a, protectedUse a → ¬ falsifies a) :
    ¬ (∀ a, changesAppearance a → falsifies a) := fun h => distinction _ covering.2 (h _ covering.1)

/-- II-II.169.2, arg. 3. The objector draws an analogy between excess adornment and clothing assigned to another sex under the convention. The reply permits a departure in a case of necessity. This exception defeats the assumption that every breach of the convention receives the same judgment. -/
theorem deuteronomys_prohibition_does_not_by_itself_identify_every_other_departure_from_a_custom_of_dress
    {A : Type}
    (departs necessary permitted : A → Prop)
    (caseOfNeed : A)
    (occasion : departs caseOfNeed ∧ necessary caseOfNeed)
    (exceptionRule : ∀ a, necessary a → permitted a) :
    ¬ (∀ a, departs a → ¬ permitted a) := fun h => h _ occasion.1 (exceptionRule _ occasion.2)

/-- II-II.169.2, s. c.. The contrary shifts the question from wearer to maker. A permitted use of an ornament defeats the antecedent of the argument condemning the maker for producing something that can only be used wrongly. It leaves deliberate assistance to a wrongful use a further question. -/
theorem a_lawful_possible_use_of_an_ornament_refutes_the_claim_that_every_use_of_the_artisans_work_is_wrong
    {U G : Type}
    (possible : G → U → Prop)
    (permitted : U → Prop)
    (ornament : G)
    (use : U)
    (available : possible ornament use)
    (lawful : permitted use) :
    ¬ (∀ u, possible ornament u → ¬ permitted u) := fun h => h _ available lawful

/-- II-II.169.2, ad 1. Aquinas says the gloss addresses wives who scorned their suffering husbands and sought others’ regard. He reads First Timothy as permitting modest adornment. Specifying two uses of adornment, one excessive and one measured, prevents transfer of the former prohibition to the latter. -/
theorem the_gloss_to_first_peter_distinguishes_the_intended_recipient_and_first_timothy_adds_a_measure
    {A : Type}
    (adorns excessive permitted : A → Prop)
    (measured immoderate : A)
    (one : adorns measured ∧ permitted measured)
    (other : adorns immoderate ∧ excessive immoderate)
    (prohibition : ∀ a, excessive a → ¬ permitted a) :
    (∃ a, adorns a ∧ ¬ permitted a) ∧ ¬ (∀ a, adorns a → ¬ permitted a) := ⟨⟨immoderate,other.1,prohibition _ other.2⟩,fun h => h _ one.1 one.2⟩

/-- II-II.169.2, ad 2. The reply distinguishes pretending to have a beauty from covering a disfigurement. It treats a deliberately false appearance separately from serious culpability, which Aquinas links here to lust or contempt. A permitted covering blocks a blanket charge of falsification. -/
theorem covering_a_change_caused_by_illness_does_not_entail_the_fiction_that_a_person_naturally_has_a_further_beauty
    {A : Type}
    (changesAppearance inventsBeauty protectsAfterIllness : A → Prop)
    (relief : A)
    (caseOfIllness : changesAppearance relief ∧ protectsAfterIllness relief)
    (distinction : ∀ a, protectsAfterIllness a → ¬ inventsBeauty a) :
    ¬ (∀ a, changesAppearance a → inventsBeauty a) := cyprians_condemnation_of_falsifying_the_divine_work_requires_a_further_step_to_reach_every_change_in_appearance changesAppearance inventsBeauty protectsAfterIllness relief caseOfIllness distinction

/-- II-II.169.2, ad 3. Aquinas distinguishes the ordinary convention and its religious interpretation from the exceptional case where no other garment is available. Necessity provides a permitted departure under his reading of Deuteronomy. -/
theorem lack_of_other_clothing_supplies_a_case_of_necessity_within_the_historical_rule_on_dress
    {A : Type}
    (departs need allowed : A → Prop)
    (availableGarment : A)
    (alternativesAbsent : departs availableGarment ∧ need availableGarment)
    (necessity : ∀ a, need a → allowed a) :
    ¬ (∀ a, departs a → ¬ allowed a) := deuteronomys_prohibition_does_not_by_itself_identify_every_other_departure_from_a_custom_of_dress departs need allowed availableGarment alternativesAbsent necessity

/-- II-II.169.2, ad 4. The fourth reply answers the contrary. Aquinas distinguishes a product every possible use of which is unlawful from a craft susceptible to good or bad use. His further proposal about civic regulation requires frequent misuse. The proof establishes that an available lawful use can coexist with this further condition. -/
theorem the_availability_of_a_lawful_use_and_the_frequency_of_misuse_ask_different_questions_about_a_craft
    {U G : Type}
    (possible : G → U → Prop)
    (permitted : U → Prop)
    (oftenMisused underCivicReview : G → Prop)
    (ornament : G)
    (use : U)
    (available : possible ornament use)
    (lawful : permitted use)
    (frequency : oftenMisused ornament)
    (furtherCondition : ∀ g, oftenMisused g → underCivicReview g) :
    ¬ (∀ u, possible ornament u → ¬ permitted u) ∧ underCivicReview ornament := ⟨a_lawful_possible_use_of_an_ornament_refutes_the_claim_that_every_use_of_the_artisans_work_is_wrong possible permitted ornament use available lawful,furtherCondition _ frequency⟩

end Aquinas.TheRomanTunicTheLiturgicalVestmentAndTheWorkOfTheArtisanDisputed
