import Scholasticism.Aquinas.SupplementSolemnAndPublicPenance
import Scholasticism.Lombard.ForgivenSinsAndAnointingArguments

namespace Aquinas.Supplement

/-- ST Suppl. 29.1. Oil in a catechumen’s anointing (objection 1). -/
theorem the_use_of_oil_in_a_nonsacramental_rite_excludes_anointing_only_if_matter_determines_the_kind_alone
    (E : Type)
    (catechumenRite sickRite : E)
    (usesOil sacrament : E → Prop)
    (sharedMatter : usesOil catechumenRite ∧ usesOil sickRite)
    (firstLimit : ¬ sacrament catechumenRite)
    (sameKind : ∀ x y, usesOil x → usesOil y → (sacrament x ↔ sacrament y))
    : ¬ sacrament sickRite := fun h => firstLimit ((sameKind catechumenRite sickRite sharedMatter.1 sharedMatter.2).mpr h)

/-- ST Suppl. 29.1. An expected figure in the earlier law (objection 2). -/
theorem absence_of_a_figure_in_the_earlier_law_would_exclude_the_rite_only_under_a_universal_typological_requirement
    (E : Type)
    (rite : E)
    (hasCorrespondingOldRite newSacrament : E → Prop)
    (noCounterpart : ¬ hasCorrespondingOldRite rite)
    (universalFigure : ∀ x, newSacrament x → hasCorrespondingOldRite x)
    : ¬ newSacrament rite := fun h => noCounterpart (universalFigure rite h)

/-- ST Suppl. 29.1. Purification, illumination and perfection (objection 3). -/
theorem exclusion_from_every_dionysian_function_would_rule_out_a_sacrament_if_the_division_is_exhaustive
    (E : Type)
    (rite : E)
    (purges illuminates perfects sacrament : E → Prop)
    (excludes : ¬ purges rite ∧ ¬ illuminates rite ∧ ¬ perfects rite)
    (dionysianDivision : ∀ x, sacrament x → purges x ∨ illuminates x ∨ perfects x)
    : ¬ sacrament rite := fun h => (dionysianDivision rite h).elim excludes.1 (fun u => u.elim excludes.2.1 excludes.2.2)

/-- ST Suppl. 29.1. A remedy for the state of departure (contrary argument 1). -/
theorem a_unique_rite_meeting_a_need_is_sacramental_if_some_sacrament_must_meet_that_need
    (E : Type)
    (anointing : E)
    (assistsDeparting sacrament : E → Prop)
    (adequacy : ∃ x, sacrament x ∧ assistsDeparting x)
    (uniqueAid : ∀ x, assistsDeparting x → x = anointing)
    : sacrament anointing := by
  obtain ⟨x, hs, ha⟩ := adequacy
  exact uniqueAid x ha ▸ hs

/-- ST Suppl. 29.1. James on a spiritual medicine (contrary argument 2). -/
theorem anointings_healing_of_sin_places_it_in_the_class_of_spiritual_medicines_under_the_scriptural_reading
    (E : Type)
    (rite : E)
    (orderedToRemission spiritualMedicine sacrament : E → Prop)
    (james : orderedToRemission rite)
    (healing : ∀ x, orderedToRemission x → spiritualMedicine x)
    (definitionInContrary : ∀ x, spiritualMedicine x → sacrament x)
    : sacrament rite := definitionInContrary rite (healing rite james)

/-- ST Suppl. 29.1. The end of the two anointings (reply 1). -/
theorem a_rite_that_only_prepares_for_baptism_and_one_that_reaches_its_own_healing_end_can_share_oil
    (E : Type)
    (catechumen sick : E)
    (usesOil onlyPrepares : E → Prop)
    (material : usesOil catechumen ∧ usesOil sick)
    (differentEnds : onlyPrepares catechumen ∧ ¬ onlyPrepares sick)
    : ∃ x y, usesOil x ∧ usesOil y ∧ onlyPrepares x ∧ ¬ onlyPrepares y := ⟨catechumen, sick, material.1, material.2, differentEnds⟩

/-- ST Suppl. 29.1. Remote figures of a later healing (reply 2). -/
theorem an_earlier_healing_can_be_a_remote_figure_without_being_a_corresponding_sacrament
    (E : Type)
    (earlierHealing : E)
    (remotelyFigures correspondingSacrament : E → Prop)
    (scripturalHealings : remotelyFigures earlierHealing)
    (noSameGenus : ¬ correspondingSacrament earlierHealing)
    : ¬ (∀ x, remotelyFigures x → correspondingSacrament x) := fun h => noSameGenus (h earlierHealing scripturalHealings)

/-- ST Suppl. 29.1. The authorial purpose of the hierarchy (reply 3). -/
theorem omission_from_a_treatise_on_hierarchy_does_not_exclude_the_purgative_and_illuminative_effects_of_a_rite
    (E : Type)
    (rite : E)
    (includedByDionysius purges illuminates : E → Prop)
    (silence : ¬ includedByDionysius rite)
    (healing : purges rite ∧ illuminates rite)
    : ¬ (∀ x, (purges x ∨ illuminates x) → includedByDionysius x) := fun h => silence (h rite (Or.inl healing.1))

/-- ST Suppl. 29.2. Repeated words and distinct bodily applications (objection 1). -/
theorem two_repetitions_would_entail_two_sacraments_if_the_part_to_whole_assignment_were_injective
    (E F : Type)
    (first second : E)
    (riteOf : E → F)
    (differentPerformances : first ≠ second)
    (assumedInjection : ∀ x y, riteOf x = riteOf y → x = y)
    : riteOf first ≠ riteOf second := fun h => differentPerformances (assumedInjection first second h)

/-- ST Suppl. 29.2. The oil and the action (objection 2). -/
theorem calling_the_action_anointing_does_not_resolve_whether_each_partial_action_is_a_complete_sacrament
    (E F : Type)
    (first second : E)
    (whole : F)
    (belongsTo : E → F → Prop)
    (different : first ≠ second)
    (components : belongsTo first whole ∧ belongsTo second whole)
    : ∃ x y s, x ≠ y ∧ belongsTo x s ∧ belongsTo y s := ⟨first, second, whole, different, components⟩

/-- ST Suppl. 29.2. Death of the minister between anointings (objection 3). -/
theorem a_change_of_minister_would_divide_a_rite_only_if_every_single_rite_had_one_identical_minister_for_all_its_parts
    (E F : Type)
    (first second : E)
    (oneRite : F)
    (ministersPartOf : E → F → Prop)
    (change : first ≠ second)
    (stages : ministersPartOf first oneRite ∧ ministersPartOf second oneRite)
    : ¬ (∀ x y r, ministersPartOf x r → ministersPartOf y r → x = y) := fun h => change (h first second oneRite stages.1 stages.2)

/-- ST Suppl. 29.2. The parallel of several immersions (contrary argument 1). -/
theorem several_immersions_in_one_baptism_counter_a_rule_counting_sacraments_by_their_repeated_bodily_acts
    (E F : Type)
    (immersionOne immersionTwo : E)
    (riteOf : E → F)
    (distinct : immersionOne ≠ immersionTwo)
    (oneBaptism : riteOf immersionOne = riteOf immersionTwo)
    : ¬ (∀ x y, riteOf x = riteOf y → x = y) := fun h => distinct (h immersionOne immersionTwo oneBaptism)

/-- ST Suppl. 29.2. The need for a later application (contrary argument 2). -/
theorem an_incomplete_first_application_cannot_itself_be_a_complete_distinct_sacrament
    (E : Type)
    (first : E)
    (complete independentSacrament : E → Prop)
    (furtherStageNeeded : ¬ complete first)
    (completeness : ∀ x, independentSacrament x → complete x)
    : ¬ independentSacrament first := fun h => furtherStageNeeded (completeness first h)

/-- ST Suppl. 29.2. Flesh, bone and the unity of a person (reply 1). -/
theorem parts_with_different_constitutions_can_belong_to_one_whole
    (E F G : Type)
    (flesh bone : E)
    (person : F)
    (matterOf : E → G)
    (partOf : E → F → Prop)
    (membership : partOf flesh person ∧ partOf bone person)
    (distinction : matterOf flesh ≠ matterOf bone)
    : ∃ x y w, matterOf x ≠ matterOf y ∧ partOf x w ∧ partOf y w := ⟨flesh, bone, person, distinction, membership⟩

/-- ST Suppl. 29.2. Anointing the senses as one action (reply 2). -/
theorem different_applications_can_form_one_complete_act_by_referring_to_one_integral_sign
    (E F : Type)
    (first second : E)
    (unitedAct : F)
    (contributesTo : E → F → Prop)
    (constitutive : contributesTo first unitedAct ∧ contributesTo second unitedAct)
    (differentApplications : first ≠ second)
    : ∃ w, contributesTo first w ∧ contributesTo second w ∧ first ≠ second := ⟨unitedAct, constitutive.1, constitutive.2, differentApplications⟩

/-- ST Suppl. 29.2. Replacement of an instrument (reply 3). -/
theorem a_substitute_can_continue_an_unfinished_rite_without_duplicating_the_completed_application
    (E F : Type)
    (successor : E)
    (earlier laterPart : F)
    (alreadyDone continuesWith : F → Prop)
    (takesUp : E → F → Prop)
    (done : alreadyDone earlier)
    (remaining : ¬ alreadyDone laterPart)
    (continuation : continuesWith laterPart ∧ takesUp successor laterPart)
    : earlier ≠ laterPart ∧ takesUp successor laterPart := ⟨fun h => remaining (h ▸ done), continuation.2⟩

/-- ST Suppl. 29.3. An argument from Gospel silence (objection 1). -/
theorem lack_of_a_gospel_institution_narrative_entails_noninstitution_only_under_a_completeness_assumption
    (E : Type)
    (anointing : E)
    (narratedInstitution institutedByChrist : E → Prop)
    (noExplicitNarrative : ¬ narratedInstitution anointing)
    (exhaustiveness : ∀ x, institutedByChrist x → narratedInstitution x)
    : ¬ institutedByChrist anointing := fun h => noExplicitNarrative (exhaustiveness anointing h)

/-- ST Suppl. 29.3. The Master’s account of apostolic institution (objection 2). -/
theorem lombards_apostolic_institution_statement_excludes_christs_institution_only_when_the_verbs_are_taken_in_the_same_sense
    (E : Type)
    (anointing : E)
    (apostlesInstituted christInstituted : E → Prop)
    (lombard : apostlesInstituted anointing)
    (exclusiveReading : ∀ x, apostlesInstituted x → ¬ christInstituted x)
    : ¬ christInstituted anointing := exclusiveReading anointing lombard

/-- ST Suppl. 29.3. From the Eucharistic example (objection 3). -/
theorem failure_to_administer_a_rite_personally_would_imply_noninstitution_only_if_institution_required_administration
    (E : Type)
    (anointing : E)
    (administeredByChrist institutedByChrist : E → Prop)
    (notGiven : ¬ administeredByChrist anointing)
    (extrapolation : ∀ x, institutedByChrist x → administeredByChrist x)
    : ¬ institutedByChrist anointing := fun h => notGiven (extrapolation anointing h)

/-- ST Suppl. 29.3. The dignity of the two laws (contrary argument 1). -/
theorem the_a_fortiori_case_for_divine_institution_uses_the_greater_dignity_of_the_new_order
    (E : Type)
    (oldRites newRites : E)
    (greaterDignity : E → E → Prop)
    (divinelyInstituted : E → Prop)
    (first : divinelyInstituted oldRites)
    (dignity : greaterDignity newRites oldRites)
    (transfer : ∀ x y, greaterDignity x y → divinelyInstituted y → divinelyInstituted x)
    : divinelyInstituted newRites := transfer newRites oldRites dignity first

/-- ST Suppl. 29.3. Institution and the power to abolish (contrary argument 2). -/
theorem the_inability_of_successors_to_abolish_a_sacrament_counts_against_an_institution_by_apostolic_office_alone
    (E : Type)
    (rite : E)
    (institutedByApostolicOffice abolishableBySuccessors : E → Prop)
    (permanence : ¬ abolishableBySuccessors rite)
    (sameAuthority : ∀ x, institutedByApostolicOffice x → abolishableBySuccessors x)
    : ¬ institutedByApostolicOffice rite := fun h => permanence (sameAuthority rite h)

/-- ST Suppl. 29.3. What Mark records (reply 1). -/
theorem an_apostolic_anointing_in_mark_can_be_narrated_without_a_narrative_of_institution
    (E : Type)
    (rite : E)
    (apostolicUseRecorded institutionNarrated : E → Prop)
    (mark : apostolicUseRecorded rite)
    (silence : ¬ institutionNarrated rite)
    : ¬ (∀ x, apostolicUseRecorded x → institutionNarrated x) := fun h => silence (h rite mark)

/-- ST Suppl. 29.3. Reading the Master’s word instituted (reply 2). -/
theorem apostolic_promulgation_of_christs_institution_is_compatible_with_lombards_attribution_under_the_proposed_reading
    (E F : Type)
    (christ apostles : E)
    (rite : F)
    (promulgates institutes : E → F → Prop)
    (sacrament : F → Prop)
    (apostolicTeaching : promulgates apostles rite)
    (status : sacrament rite)
    (lawgiver : ∀ s, sacrament s → institutes christ s)
    : promulgates apostles rite ∧ institutes christ rite := by
  have h := apostolic_promulgation_is_consistent_with_institution_by_christ E F christ apostles rite promulgates institutes sacrament apostolicTeaching status lawgiver
  exact ⟨h.2, h.1⟩

/-- ST Suppl. 29.3. Fittingness for Christ as recipient (reply 3). -/
theorem an_administration_limited_to_rites_christ_received_as_examples_excludes_anointing_without_excluding_its_institution
    (E : Type)
    (rite : E)
    (fittingForChrist receivedAsExample administered : E → Prop)
    (sinlessness : ¬ fittingForChrist rite)
    (exemplaryReceipt : ∀ x, receivedAsExample x → fittingForChrist x)
    (practice : ∀ x, administered x → receivedAsExample x)
    : ¬ administered rite := fun h => sinlessness (exemplaryReceipt rite (practice rite h))

/-- Supplement 29.1 ad 1. Lombard IV.23 c.2 identifies the two uses of oil.
The reply adds the difference between a preparation and a principal healing. -/
theorem the_two_uses_of_oil_in_the_masters_list_leave_the_preparation_for_baptism_distinct_from_the_principal_healing {Rite End : Type}
    (baptismal sick : Rite) (reception healing : End) (endOf : Rite → End)
    (usesOil onlyPrepares : Rite → Prop)
    (shared : usesOil baptismal ∧ usesOil sick)
    (first : endOf baptismal = reception) (second : endOf sick = healing)
    (distinctEnds : reception ≠ healing)
    (preparation : ∀ r, endOf r = reception → onlyPrepares r)
    (principal : ∀ r, endOf r = healing → ¬ onlyPrepares r) :
    baptismal ≠ sick ∧ (∃ x y, usesOil x ∧ usesOil y ∧ onlyPrepares x ∧ ¬ onlyPrepares y) := by
  have uses := Lombard.anointing_at_baptism_and_anointing_the_sick_are_distinguishable_even_where_both_employ_oil baptismal sick reception healing endOf usesOil shared first second distinctEnds
  exact ⟨uses.2.1, a_rite_that_only_prepares_for_baptism_and_one_that_reaches_its_own_healing_end_can_share_oil Rite baptismal sick usesOil onlyPrepares uses.1
    ⟨preparation baptismal first, principal sick second⟩⟩

/-- Supplement 29.3 ad 2. James 5:14–15 attests the apostolic directions
Lombard IV.23 c.3 adduces. The Scriptum IV.23.1.1 qc.3 ad 2 and its excerpt in
the Supplement qualify his language of institution by the distinction of offices. -/
theorem james_instruction_supports_the_masters_attribution_while_the_instituting_lawgiver_and_the_apostolic_teachers_remain_distinct {Witness Agent Rite : Type}
    (james : Witness) (christ apostles : Agent) (rite : Rite)
    (apostolic : Witness → Prop) (prayer oil : Witness → Rite → Prop)
    (taught masterAttributes sacrament : Rite → Prop)
    (promulgates institutes : Agent → Rite → Prop)
    (apostle : apostolic james) (prays : prayer james rite) (anoints : oil james rite)
    (testimony : ∀ w r, apostolic w → prayer w r → oil w r → taught r)
    (master : ∀ r, taught r → masterAttributes r)
    (communication : ∀ r, taught r → promulgates apostles r)
    (status : sacrament rite) (lawgiver : ∀ r, sacrament r → institutes christ r)
    (distinctAgents : christ ≠ apostles) :
    (masterAttributes rite ∧ promulgates apostles rite ∧ institutes christ rite) ∧
    ¬ (∀ x y r, promulgates x r → institutes y r → x = y) := by
  have citation := Lombard.james_prescription_of_prayer_and_anointing_is_the_apostolic_testimony_on_which_lombard_assigns_the_rite_to_the_apostles james rite apostolic prayer oil taught masterAttributes
    apostle prays anoints testimony master
  have roles := apostolic_promulgation_of_christs_institution_is_compatible_with_lombards_attribution_under_the_proposed_reading Agent Rite christ apostles rite promulgates institutes sacrament
    (communication rite citation.1.1) status lawgiver
  exact ⟨⟨citation.1.2, roles⟩, fun collapse => distinctAgents (collapse apostles christ rite roles.1 roles.2).symm⟩

end Aquinas.Supplement
