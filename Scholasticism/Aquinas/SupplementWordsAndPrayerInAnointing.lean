import Scholasticism.Aquinas.SupplementTheMatterOfAnointing

namespace Aquinas.Supplement

/-- ST Suppl. 29.7. Attribution to the founder (objection 1). -/
theorem failure_to_find_a_transmitted_institution_of_the_form_excludes_it_only_under_a_transmission_and_evidence_rule
    (E : Type)
    (rite : E)
    (hasForm formFromFounder writtenWitness : E → Prop)
    (absence : ¬ writtenWitness rite)
    (origin : ∀ x, hasForm x → formFromFounder x)
    (evidence : ∀ x, formFromFounder x → writtenWitness x)
    : ¬ hasForm rite := fun h => absence (evidence rite (origin rite h))

/-- ST Suppl. 29.7. Two churches and their wording (objection 2). -/
theorem variation_of_words_would_exclude_a_common_form_if_fixed_form_required_verbatim_identity
    (E F : Type)
    (first second : E)
    (wording : E → F)
    (hasForm : Prop)
    (localVariation : wording first ≠ wording second)
    (uniformity : hasForm → ∀ x y, wording x = wording y)
    : ¬ hasForm := fun h => localVariation (uniformity h first second)

/-- ST Suppl. 29.7. The alleged exclusive purpose of the words (objection 3). -/
theorem a_prior_blessing_displaces_the_words_only_if_their_sole_function_is_to_give_the_matter_a_first_blessing
    (E : Type)
    (oil : E)
    (preconsecrated needsFirstBlessing needsWords : E → Prop)
    (preparation : preconsecrated oil)
    (firstStepDone : ∀ x, preconsecrated x → ¬ needsFirstBlessing x)
    (exclusiveFunction : ∀ x, needsWords x → needsFirstBlessing x)
    : ¬ needsWords oil := fun h => firstStepDone oil preparation (exclusiveFunction oil h)

/-- ST Suppl. 29.7. Words and things in a sacrament (contrary argument 1). -/
theorem lombards_rule_on_things_and_words_supplies_a_verbal_form_for_this_sacrament
    (E : Type)
    (rite : E)
    (newSacrament verbalConstituent verbalForm : E → Prop)
    (standing : newSacrament rite)
    (lombard : ∀ x, newSacrament x → verbalConstituent x)
    (wordAsForm : ∀ x, verbalConstituent x → verbalForm x)
    : verbalForm rite := wordAsForm rite (lombard rite standing)

/-- ST Suppl. 29.7. The Church’s observance (contrary argument 2). -/
theorem church_practice_provides_a_witness_to_the_use_of_words_in_anointing
    (E F : Type)
    (church : E)
    (words : F)
    (usesAtAnointing : E → F → Prop)
    (observance : usesAtAnointing church words)
    : ¬ (∀ x y, ¬ usesAtAnointing x y) := fun h => h church words observance

/-- ST Suppl. 29.7. Reception and transmission (reply 1). -/
theorem apostolic_transmission_can_supply_to_the_church_a_form_not_explicit_in_scripture
    (E : Type)
    (form : E)
    (receivedFromLord handedOnByApostles explicitlyInScripture knownInChurch : E → Prop)
    (received : receivedFromLord form)
    (transmitted : handedOnByApostles form)
    (unwritten : ¬ explicitlyInScripture form)
    (ecclesialReception : ∀ x, receivedFromLord x → handedOnByApostles x → knownInChurch x)
    : knownInChurch form ∧ ¬ explicitlyInScripture form := ⟨ecclesialReception form received transmitted, unwritten⟩

inductive AnointingUtterance where
  | petitionAlone | prefaceAlone | prefaceThenPetition
  deriving DecidableEq

def containsAnointingPetition : AnointingUtterance → Bool
  | .petitionAlone | .prefaceThenPetition => true
  | .prefaceAlone => false

def includesAnointingPreface : AnointingUtterance → Bool
  | .petitionAlone => false
  | .prefaceAlone | .prefaceThenPetition => true

/-- ST Suppl. 29.7 ad 2. Essential petition and variable local preface. -/
theorem retaining_the_petition_allows_variation_in_the_preliminary_formula (u : AnointingUtterance) :
    (containsAnointingPetition u = true ↔ u = .petitionAlone ∨ u = .prefaceThenPetition) ∧
    (∃ x y, x ≠ y ∧ containsAnointingPetition x = true ∧ containsAnointingPetition y = true ∧
      includesAnointingPreface x ≠ includesAnointingPreface y) := by
  constructor
  · cases u <;> decide
  · exact ⟨.petitionAlone, .prefaceThenPetition, by decide, rfl, rfl, by decide⟩

/-- ST Suppl. 29.7. From the preparation of matter to use (reply 3). -/
theorem the_two_blessings_of_baptism_supply_the_parallel_between_material_preparation_and_actual_use
    (E : Type)
    (baptism anointing : E)
    (matterAlreadyBlessed wordsInUse : E → Prop)
    (baptismalCase : matterAlreadyBlessed baptism ∧ wordsInUse baptism)
    (oilCase : matterAlreadyBlessed anointing ∧ wordsInUse anointing)
    : ¬ (∀ x, matterAlreadyBlessed x → ¬ wordsInUse x) ∧ wordsInUse anointing := ⟨fun h => h baptism baptismalCase.1 baptismalCase.2, oilCase.2⟩

/-- ST Suppl. 29.8. The force of an indicative (objection 1). -/
theorem a_certain_effect_entails_an_indicative_only_if_petition_cannot_express_that_certainty
    (E : Type)
    (rite : E)
    (certainEffect mustExpressCertainty requiresIndicative : E → Prop)
    (newLaw : certainEffect rite)
    (expression : ∀ x, certainEffect x → mustExpressCertainty x)
    (grammar : ∀ x, mustExpressCertainty x → requiresIndicative x)
    : requiresIndicative rite := grammar rite (expression rite newLaw)

/-- ST Suppl. 29.8. An intention expressed by words (objection 2). -/
theorem the_need_to_express_ministerial_intention_entails_an_indicative_only_under_an_exclusive_theory_of_expression
    (E : Type)
    (words : E)
    (mustConveyIntention indicative : E → Prop)
    (requirement : mustConveyIntention words)
    (exclusivity : ∀ x, mustConveyIntention x → indicative x)
    : indicative words := exclusivity words requirement

/-- ST Suppl. 29.8. A local indicative formula (objection 3). -/
theorem the_presence_of_a_preliminary_indicative_cannot_establish_its_universality_without_an_extra_uniformity_rule
    (E : Type)
    (localChurch : E)
    (usesIndicative : E → Prop)
    (localPractice : usesIndicative localChurch)
    (generalization : ∀ x y, usesIndicative x → usesIndicative y)
    : ∀ y, usesIndicative y := fun y => generalization localChurch y localPractice

/-- ST Suppl. 29.8. The universal-practice test (contrary argument 1). -/
theorem a_formula_omitted_by_a_church_fails_the_universal_practice_test_for_essential_words
    (E F : Type)
    (church : E)
    (indicative petition : F)
    (usedBy : F → E → Prop)
    (essentialWords : F → Prop)
    (variance : ¬ usedBy indicative church)
    (petitionCommon : ∀ x, usedBy petition x)
    (necessary : ∀ f, essentialWords f → ∀ x, usedBy f x)
    : ¬ essentialWords indicative ∧ usedBy petition church := ⟨fun h => variance (necessary indicative h church), petitionCommon church⟩

/-- ST Suppl. 29.8. The prayer of faith (contrary argument 2). -/
theorem attribution_of_effect_to_the_prayer_identifies_it_as_form_under_the_contrarys_principle
    (E : Type)
    (prayer : E)
    (bearsEfficacy isForm : E → Prop)
    (james : bearsEfficacy prayer)
    (formalCause : ∀ x, bearsEfficacy x → isForm x)
    : isForm prayer := formalCause prayer james

/-- ST Suppl. 29.8. Certainty on the side of the sacrament (reply 1). -/
theorem an_insincere_recipient_who_intends_to_receive_the_rite_blocks_a_guarantee_from_intention_alone
    (E : Type)
    (person : E)
    (intendsReceipt insincere obtainsEffect : E → Prop)
    (intention : intendsReceipt person)
    (obstacle : insincere person)
    (blocks : ∀ x, insincere x → ¬ obtainsEffect x)
    : ¬ (∀ x, intendsReceipt x → obtainsEffect x) := fun h => blocks person obstacle (h person intention)

/-- ST Suppl. 29.8. The reference to this anointing (reply 2). -/
theorem naming_the_act_in_the_petition_can_specify_the_ministers_intention_without_a_first_person_declaration
    (E : Type)
    (prayer : E)
    (refersToPresentAnointing conveysIntention indicative : E → Prop)
    (reference : refersToPresentAnointing prayer)
    (grammaticalForm : ¬ indicative prayer)
    (indication : ∀ x, refersToPresentAnointing x → conveysIntention x)
    : ∃ x, conveysIntention x ∧ ¬ indicative x := ⟨prayer, indication prayer reference, grammaticalForm⟩

/-- ST Suppl. 29.8. A preparation for the prayer (reply 3). -/
theorem a_preface_can_prepare_the_ministers_intention_without_being_the_constitutive_petition
    (E : Type)
    (preface prayer : E)
    (preparesIntention containsPetition : E → Prop)
    (preparation : preparesIntention preface)
    (division : ¬ containsPetition preface ∧ containsPetition prayer)
    : preface ≠ prayer ∧ preparesIntention preface := ⟨fun h => division.1 (h ▸ division.2), preparation⟩

/-- ST Suppl. 29.9. What the formula must name (objection 1). -/
theorem a_rule_demanding_an_explicit_material_name_would_rule_out_a_formula_identifying_the_matter_by_its_act
    (E : Type)
    (prayer : E)
    (explicitlyNamesMatter fitForm : E → Prop)
    (absence : ¬ explicitlyNamesMatter prayer)
    (assumedRule : ∀ x, fitForm x → explicitlyNamesMatter x)
    : ¬ fitForm prayer := fun h => absence (assumedRule prayer h)

/-- ST Suppl. 29.9. The shared source of sacramental effects (objection 2). -/
theorem common_dependence_on_mercy_would_impose_common_wording_only_under_a_rule_equating_source_with_expression
    (E : Type)
    (other anointing : E)
    (byMercy namesMercy : E → Prop)
    (source : byMercy other ∧ byMercy anointing)
    (elsewhere : ¬ namesMercy other)
    (parallel : ∀ x y, byMercy x → byMercy y → (namesMercy x ↔ namesMercy y))
    : ¬ namesMercy anointing := fun h => elsewhere ((parallel other anointing source.1 source.2).mpr h)

/-- ST Suppl. 29.9. Two effects and one named effect (objection 3). -/
theorem the_omission_of_bodily_healing_counts_against_the_prayer_only_if_every_possible_effect_requires_expression
    (E : Type)
    (bodilyHealing : E)
    (possibleEffect namedInPrayer : E → Prop)
    (james : possibleEffect bodilyHealing)
    (omission : ¬ namedInPrayer bodilyHealing)
    : ¬ (∀ x, possibleEffect x → namedInPrayer x) := fun h => omission (h bodilyHealing james)

/-- ST Suppl. 29.9. The act as a sign of its material (reply 1). -/
theorem inference_from_the_named_act_to_the_material_can_differ_between_two_sacramental_forms
    (E : Type)
    (anointing confirmation : E)
    (identifiesMatterByAct : E → Prop)
    (anointingIsTransparent : identifiesMatterByAct anointing)
    (comparison : ¬ identifiesMatterByAct confirmation)
    : anointing ≠ confirmation ∧ ¬ (∀ x, identifiesMatterByAct x) := ⟨fun h => comparison (h ▸ anointingIsTransparent), fun h => comparison (h confirmation)⟩

/-- ST Suppl. 29.9. Mercy and misery (reply 2). -/
theorem the_recipients_specific_condition_can_make_mercy_an_appropriate_theme_in_this_form
    (E : Type)
    (sickPerson : E)
    (inMisery fittingToNameMercy : E → Prop)
    (illness : inMisery sickPerson)
    (relationToMisery : ∀ x, inMisery x → fittingToNameMercy x)
    : ∃ x, inMisery x ∧ fittingToNameMercy x := ⟨sickPerson, illness, relationToMisery sickPerson illness⟩

/-- ST Suppl. 29.9. The conditional bodily benefit (reply 3). -/
theorem an_effect_that_can_fail_without_an_obstacle_is_outside_the_rule_for_naming_the_regular_principal_effect
    (E F : Type)
    (patient : E)
    (health : F)
    (unobstructed : E → Prop)
    (receives : E → F → Prop)
    (requiredByPrincipalEffectRule : F → Prop)
    (openRecipient : unobstructed patient)
    (noCure : ¬ receives patient health)
    (test : ∀ e, requiredByPrincipalEffectRule e → ∀ x, unobstructed x → receives x e)
    : ¬ requiredByPrincipalEffectRule health := fun h => noCure (test health h patient openRecipient)

end Aquinas.Supplement
