import Scholasticism.Aquinas.InitiationParticipationAndPurificationOfTheWorshipper

namespace Aquinas.MoralObligationRemembranceAndTheUsesOfCeremonialObservance

/-- I-II.102.6, arg. 1. The objection moves from created goodness to permission in Leviticus 11. Its scope requires a rule licensing every creature as food for these worshippers. -/
theorem first_timothys_goodness_of_created_food_excludes_legal_restrictions_only_if_every_good_food_is_legally_available_in_every_state
    {F : Type}
    (food : F)
    (good allowed : F → Prop)
    (timothy : good food)
    (license : ∀ f, good f → allowed f) :
    allowed food := license food timothy

/-- I-II.102.6, ad 1. Matthew 15 distinguishes food from the acts that soil the heart. Aquinas allows an accidental relation to guilt through disobedience, a vow or immoderate desire. His physical and figural accounts answer other questions. -/
theorem two_uses_of_one_food_can_differ_in_guilt_owing_to_a_vow_or_a_command_without_a_change_in_the_foods_nature
    {O F : Type}
    (obedient breach : O)
    (food : F)
    (taken : O → F)
    (guilty violatesVow : O → Prop)
    (material : taken obedient = food ∧ taken breach = food)
    (faithful : ¬ guilty obedient)
    (promise : violatesVow breach)
    (obligation : ∀ t, violatesVow t → guilty t) :
    (taken obedient = taken breach ∧ ¬ guilty obedient ∧ guilty breach) ∧ ¬ (∀ x y, taken x = taken y → guilty x → guilty y) := by
  have same := material.1.trans material.2.symm
  have fault := obligation breach promise
  exact ⟨⟨same,faithful,fault⟩,fun all => faithful (all breach obedient same.symm fault)⟩

/-- I-II.102.6, arg. 2. The objector compares the permission of Genesis 9 with the lack of a ritual classification for plants, even when a plant is dangerous. -/
theorem the_absence_of_a_ritual_ban_on_a_harmful_plant_tests_harm_as_a_sufficient_criterion_for_prohibiting_animal_food
    {F : Type}
    (plant : F)
    (harmful legallyUnclean : F → Prop)
    (danger : harmful plant)
    (plantRule : ¬ legallyUnclean plant) :
    ¬ (∀ f, harmful f → legallyUnclean f) := fun all => plantRule (all plant danger)

/-- I-II.102.6, ad 2. Aquinas sets the pre-flood use of plants beside the later permission of meat in Genesis 9 and connects simplicity of life with ease of provision under the conditions he describes. -/
theorem the_reported_simplicity_of_gathering_plants_is_a_distinct_reason_from_natural_harm_for_treating_food_classes_differently
    {F : Type}
    (produce difficultAnimal : F)
    (availableWithLittleCare simpleChoice : F → Prop)
    (plant : availableWithLittleCare produce)
    (animal : ¬ availableWithLittleCare difficultAnimal)
    (simple : ∀ f, simpleChoice f ↔ availableWithLittleCare f) :
    (simpleChoice produce ∧ ¬ simpleChoice difficultAnimal) ∧ produce ≠ difficultAnimal := ⟨⟨(simple produce).2 plant,fun h => animal ((simple difficultAnimal).1 h)⟩,fun e => animal (e ▸ plant)⟩

/-- I-II.102.6, arg. 3. The objection works with Aquinas’s inherited physiology of flesh and blood. His short third reply refers readers back to the preceding reasons. -/
theorem the_permission_to_eat_some_flesh_blocks_the_rule_that_a_food_must_inherit_the_ritual_status_of_its_material_origin
    {F : Type}
    (flesh blood : F)
    (derivesFrom : F → F → Prop)
    (forbidden : F → Prop)
    (physiology : derivesFrom flesh blood)
    (rules : forbidden blood ∧ ¬ forbidden flesh) :
    ¬ (∀ a b, derivesFrom a b → forbidden b → forbidden a) := fun all => rules.2 (all flesh blood physiology rules.1)

/-- I-II.102.6, arg. 4. The argument from Matthew 10 concerns what the dead subject can experience. Its extension to all reasons for the prohibition is an additional inference. -/
theorem the_lack_of_sensation_after_death_excludes_harm_to_the_animal_without_alone_settling_the_moral_quality_of_the_living_agents_choice
    {A : Type}
    (act : A)
    (affectsAnimal inappropriate : A → Prop)
    (death : ¬ affectsAnimal act)
    (transfer : ∀ a, inappropriate a → affectsAnimal a) :
    ¬ inappropriate act := fun h => death (transfer act h)

/-- I-II.102.6, ad 4. Aquinas assigns the sign of cruelty to the agent’s disposition. The alternative historical explanation and the two moral and Christological figures are additional readings. -/
theorem the_absence_of_suffering_in_a_dead_animal_does_not_exclude_a_judgment_concerning_the_compassion_of_the_living_agent
    {A : Type}
    (choice : A)
    (perceivedByAnimal expressesCruelDisposition hasMoralBearing : A → Prop)
    (death : ¬ perceivedByAnimal choice)
    (agentDatum : expressesCruelDisposition choice)
    (ethics : ∀ a, expressesCruelDisposition a → hasMoralBearing a) :
    (hasMoralBearing choice ∧ ¬ perceivedByAnimal choice) ∧ ¬ (∀ a, hasMoralBearing a → perceivedByAnimal a) := by
  have h := ethics choice agentDatum
  exact ⟨⟨h,death⟩,fun all => death (all choice h)⟩

/-- I-II.102.6, arg. 5. The argument compares the firstborn in human beings and animals with the earliest growth of newly planted trees in Leviticus 19. -/
theorem the_first_produce_of_a_tree_should_be_offered_under_the_objections_unqualified_extension_of_the_rule_about_firstborn_animals
    {F : Type}
    (firstGrowth firstborn : F)
    (first offered : F → Prop)
    (cases : first firstborn ∧ first firstGrowth)
    (animalRule : offered firstborn)
    (transfer : ∀ x y, first x → first y → offered x → offered y) :
    offered firstGrowth := transfer firstborn firstGrowth cases.1 cases.2 animalRule

/-- I-II.102.6, ad 5. Leviticus 19 distinguishes the earlier restricted produce, the fourth year set apart and the fifth year available for eating. Aquinas reads the fourth as first among fruits admitted to the category. -/
theorem the_fourth_year_gives_the_first_fruit_admitted_for_an_offering_although_it_is_not_the_first_year_of_growth
    {Y : Type}
    (first fourth fifth : Y)
    (produces consecrated availableForEating : Y → Prop)
    (firstYear : produces first ∧ ¬ consecrated first)
    (fourthYear : produces fourth ∧ consecrated fourth ∧ ¬ availableForEating fourth)
    (fifthYear : availableForEating fifth) :
    (produces first ∧ consecrated fourth ∧ availableForEating fifth) ∧ first ≠ fourth ∧ fourth ≠ fifth := ⟨⟨firstYear.1,fourthYear.2.1,fifthYear⟩,fun e => firstYear.2 (e.symm ▸ fourthYear.2.1),fun e => fourthYear.2.2 (e.symm ▸ fifthYear)⟩

/-- I-II.102.6, arg. 6. The objection appeals to the garment’s relation to the body against textile and clothing restrictions. -/
theorem the_external_character_of_clothing_excludes_it_from_religious_regulation_only_under_a_rule_that_religious_acts_must_be_internal
    {G : Type}
    (garment : G)
    (external regulated : G → Prop)
    (visible : external garment)
    (restriction : ∀ g, regulated g → ¬ external g) :
    ¬ regulated garment := fun h => restriction garment h visible

/-- I-II.102.6, ad 6. Sirach 19 supplies the reading of dress as expressing something about the wearer. Aquinas also reports ritual and moral rationales for the particular prohibitions. -/
theorem an_external_garment_can_profess_a_peoples_allegiance_and_therefore_have_a_role_in_worship
    {G : Type}
    (garment : G)
    (visible distinguishes testifies relevant : G → Prop)
    (apparel : visible garment ∧ distinguishes garment)
    (signification : ∀ g, distinguishes g → testifies g)
    (relation : ∀ g, testifies g → relevant g) :
    (visible garment ∧ relevant garment) ∧ ¬ (∀ g, visible g → ¬ relevant g) := by
  have h := relation garment (signification garment apparel.2)
  exact ⟨⟨apparel.1,h⟩,fun all => all garment apparel.1 h⟩

/-- I-II.102.6, arg. 7. The contrast between heart and visible signs is the basis of the objection to fringes, the doorpost and the sign on the hand. -/
theorem an_internal_seat_of_memory_excludes_external_reminders_only_if_a_reminder_must_itself_be_the_bearer_of_memory
    {G : Type}
    (fringe : G)
    (bearsMemory canRemind : G → Prop)
    (outward : ¬ bearsMemory fringe)
    (sameSubject : ∀ g, canRemind g → bearsMemory g) :
    ¬ canRemind fringe := fun h => outward (sameSubject fringe h)

/-- I-II.102.6, ad 7. Numbers 15 gives the visible reminder. Jerome on Matthew 23 gives the Decalogue account repeated by Aquinas. Maimonides legislates four specified pericopes in the Mishneh Torah. A statement in one report does not fix the list given in the other. -/
theorem a_visible_fringe_can_occasion_remembrance_without_itself_remembering_and_the_two_reports_of_the_contents_of_tefillin_have_distinct_scopes
    {G T : Type}
    (fringe : G)
    (decalogue fourPassages : T)
    (reminds bearsMemory : G → Prop)
    (jeromeDescription rabbinicPrescription : T → Prop)
    (numbers : reminds fringe)
    (outward : ¬ bearsMemory fringe)
    (jerome : jeromeDescription decalogue)
    (rambam : rabbinicPrescription fourPassages)
    (exclusiveList : ∀ t, rabbinicPrescription t → t = fourPassages)
    (texts : decalogue ≠ fourPassages) :
    (reminds fringe ∧ ¬ bearsMemory fringe) ∧ (jeromeDescription decalogue ∧ rabbinicPrescription fourPassages) ∧ ¬ (∀ t, jeromeDescription t → rabbinicPrescription t) := ⟨⟨numbers,outward⟩,⟨jerome,rambam⟩,fun all => texts (exclusiveList decalogue (all decalogue jerome))⟩

/-- I-II.102.6, arg. 8. First Corinthians 9 interprets the ox in relation to the apostolic worker. The objection assumes a precept could serve no other end if God does not require the animal for its own sake. -/
theorem the_inference_from_pauls_question_about_oxen_to_the_absence_of_any_divine_precept_on_them_requires_one_exhaustive_purpose
    {R : Type}
    (oxRule : R)
    (directConcernForAnimal ordered : R → Prop)
    (paul : ¬ directConcernForAnimal oxRule)
    (onlyPurpose : ∀ r, ordered r → directConcernForAnimal r) :
    ¬ ordered oxRule := fun h => paul (onlyPurpose oxRule h)

/-- I-II.102.6, ad 8. Aquinas distinguishes the animal as a being that can suffer, the agent’s habit of mercy, and the apostolic application of Deuteronomy 25. The two practical effects have different beneficiaries. -/
theorem pity_exercised_toward_a_suffering_animal_can_train_pity_for_people_and_the_ox_text_can_also_ground_support_for_a_preacher
    {R : Type}
    (oxRule : R)
    (trainsPityForAnimals disposesHumanMercy figuresMinistry groundsSupport : R → Prop)
    (animal : trainsPityForAnimals oxRule)
    (disposition : ∀ r, trainsPityForAnimals r → disposesHumanMercy r)
    (paul : figuresMinistry oxRule)
    (apostolic : ∀ r, figuresMinistry r → groundsSupport r) :
    disposesHumanMercy oxRule ∧ groundsSupport oxRule := ⟨disposition oxRule animal,apostolic oxRule paul⟩

/-- I-II.102.6, arg. 9. The objection moves from classes of things eaten to how a field is cultivated. -/
theorem the_absence_of_a_clean_and_unclean_division_for_plants_excludes_rules_about_sowing_only_if_the_two_divisions_are_identical
    {R : Type}
    (mixedSeed : R)
    (concernsDiet regulatedCultivation : R → Prop)
    (domain : ¬ concernsDiet mixedSeed)
    (transfer : ∀ r, regulatedCultivation r → concernsDiet r) :
    ¬ regulatedCultivation mixedSeed := fun h => domain (transfer mixedSeed h)

/-- I-II.102.6, ad 9. Aquinas reads the vineyard or field as the Church, and the additional seed as alien doctrine. This explains the scope of his figural inference. -/
theorem a_rule_about_mixed_seed_can_address_the_signification_of_sowing_without_classifying_either_seed_as_unclean_food
    {R : Type}
    (mixture : R)
    (figuresTeaching distinguishesDoctrine classifiesAsFood : R → Prop)
    (vineyard : figuresTeaching mixture)
    (exposition : ∀ r, figuresTeaching r → distinguishesDoctrine r)
    (diet : ¬ classifiesAsFood mixture) :
    (distinguishesDoctrine mixture ∧ ¬ classifiesAsFood mixture) ∧ ¬ (∀ r, distinguishesDoctrine r → classifiesAsFood r) := by
  have h := exposition mixture vineyard
  exact ⟨⟨h,diet⟩,fun all => diet (all mixture h)⟩

/-- I-II.102.6, arg. 10. The objection about silver and gold from images assumes control of a material gives unrestricted permission for its appropriation. It separately questions the rule concerning the camp in Deuteronomy 23. -/
theorem human_control_over_inanimate_metal_does_not_entail_permission_to_keep_every_object_formed_from_it
    {M : Type}
    (idolGold : M)
    (controlled forbidden : M → Prop)
    (power : controlled idolGold)
    (deuteronomy : forbidden idolGold) :
    ¬ (∀ m, controlled m → ¬ forbidden m) := fun all => all idolGold power deuteronomy

/-- I-II.102.6, arg. 10. The missing answer is reconstructed here only as the supplement printed in later editions. Deuteronomy 7 extends the ban to material taken from the idol. Deuteronomy 23 gives holiness of the camp in view of the Lord’s presence. The rule about the camp does not rest on that material ban. -/
theorem the_editorial_supplement_on_idol_gold_and_the_cleanliness_of_the_camp_supplies_two_distinct_reasons_for_the_two_commands_challenged
    {R : Type}
    (gold camp : R)
    (connectedToIdol signifiesHolyPresence restricted promotesFitness justified : R → Prop)
    (deutSeven : connectedToIdol gold)
    (anathema : ∀ r, connectedToIdol r → restricted r)
    (deutTwentyThree : signifiesHolyPresence camp)
    (holiness : ∀ r, signifiesHolyPresence r → promotesFitness r)
    (separateGrounds : ∀ r, restricted r ∨ promotesFitness r → justified r)
    (distinction : ¬ connectedToIdol camp) :
    (restricted gold ∧ justified gold) ∧ (promotesFitness camp ∧ justified camp) ∧ ¬ (∀ r, justified r → connectedToIdol r) := by
  have g := anathema gold deutSeven
  have c := holiness camp deutTwentyThree
  have j := separateGrounds camp (Or.inr c)
  exact ⟨⟨g,separateGrounds gold (Or.inl g)⟩,⟨c,j⟩,fun all => distinction (all camp j)⟩

/-- I-II.102.6, arg. 11. The objection points to Tobit’s burial of others and its praise. To extend it to priests on duty, a principle about the service of every office is still required. -/
theorem tobits_example_of_burying_the_dead_challenges_a_general_exclusion_of_funeral_rites_from_the_works_of_piety
    {A : Type}
    (burial : A)
    (praised pious : A → Prop)
    (tobit : praised burial)
    (reason : ∀ a, praised a → pious a) :
    pious burial ∧ ¬ (∀ a, ¬ pious a) := by
  have h := reason burial tobit
  exact ⟨h,fun all => all burial h⟩

/-- I-II.102.6, ad 11. The exception for close relatives is assigned to lesser priests. The obligation of continual readiness supplies a distinct premise for the high priest. The figure of avoiding dead works is a further reading. -/
theorem continual_readiness_of_the_high_priest_and_the_periodic_service_of_other_priests_explain_the_different_funeral_exceptions_in_leviticus
    {P : Type}
    (high lesser : P)
    (alwaysReady mayAttendCloseKin : P → Prop)
    (chief : alwaysReady high)
    (rule : ∀ p, alwaysReady p → ¬ mayAttendCloseKin p)
    (family : mayAttendCloseKin lesser) :
    (¬ mayAttendCloseKin high ∧ mayAttendCloseKin lesser) ∧ high ≠ lesser ∧ ¬ (∀ p, alwaysReady p) := by
  have h := rule high chief
  exact ⟨⟨h,family⟩,fun e => h (e.symm ▸ family),fun all => rule lesser (all lesser) family⟩

/-- I-II.102.6, s. c.. The counterauthority takes the distinctive instruction of Deuteronomy 18 as evidence of a purpose in the people’s vocation. -/
theorem a_differing_observance_can_have_an_intelligible_purpose_in_marking_the_people_addressed_in_deuteronomy_eighteen
    {R : Type}
    (observance : R)
    (differentiates directsToWorship hasPurpose : R → Prop)
    (deuteronomy : differentiates observance)
    (office : ∀ r, differentiates r → directsToWorship r)
    (endDatum : ∀ r, directsToWorship r → hasPurpose r) :
    hasPurpose observance := endDatum observance (office observance deuteronomy)

/-- I-II.102.6, co.. First Corinthians 10 supplies a figural reading. The common and priestly determinations retain their different immediate subjects under the old law. -/
theorem a_common_observance_and_a_more_restricted_priestly_observance_can_both_figure_christian_life_while_differing_in_their_ancient_subject
    {R : Type}
    (common priestly : R)
    (concernsWholePeople concernsPriests servesWorship figuresChristianLife : R → Prop)
    (people : concernsWholePeople common)
    (ministers : concernsPriests priestly ∧ ¬ concernsWholePeople priestly)
    (office : ∀ r, concernsWholePeople r ∨ concernsPriests r → servesWorship r)
    (paul : ∀ r, servesWorship r → figuresChristianLife r) :
    (servesWorship common ∧ figuresChristianLife common) ∧ (servesWorship priestly ∧ figuresChristianLife priestly) ∧ common ≠ priestly := by
  have c := office common (Or.inl people)
  have p := office priestly (Or.inr ministers.1)
  exact ⟨⟨c,paul common c⟩,⟨p,paul priestly p⟩,fun e => ministers.2 (e ▸ people)⟩

end Aquinas.MoralObligationRemembranceAndTheUsesOfCeremonialObservance
