theory Moral_Obligation_Remembrance_And_The_Uses_Of_Ceremonial_Observance
  imports Initiation_Participation_And_Purification_Of_The_Worshipper
begin

lemma first_timothys_goodness_of_created_food_excludes_legal_restrictions_only_if_every_good_food_is_legally_available_in_every_state:
  fixes food :: "'f"
    and good allowed :: "'f \<Rightarrow> bool"
  assumes "good food"
    "\<forall> f. good f \<longrightarrow> allowed f"
  shows "allowed food"
  using assms by blast

lemma two_uses_of_one_food_can_differ_in_guilt_owing_to_a_vow_or_a_command_without_a_change_in_the_foods_nature:
  fixes obedient breach :: "'o"
    and food :: "'f"
    and taken :: "'o \<Rightarrow> 'f"
    and guilty violatesVow :: "'o \<Rightarrow> bool"
  assumes "taken obedient = food \<and> taken breach = food"
    "\<not> guilty obedient"
    "violatesVow breach"
    "\<forall> t. violatesVow t \<longrightarrow> guilty t"
  shows "(taken obedient = taken breach \<and> \<not> guilty obedient \<and> guilty breach) \<and> \<not> (\<forall> x y. taken x = taken y \<longrightarrow> guilty x \<longrightarrow> guilty y)"
  using assms by metis

lemma the_absence_of_a_ritual_ban_on_a_harmful_plant_tests_harm_as_a_sufficient_criterion_for_prohibiting_animal_food:
  fixes plant :: "'f"
    and harmful legallyUnclean :: "'f \<Rightarrow> bool"
  assumes "harmful plant"
    "\<not> legallyUnclean plant"
  shows "\<not> (\<forall> f. harmful f \<longrightarrow> legallyUnclean f)"
  using assms by blast

lemma the_reported_simplicity_of_gathering_plants_is_a_distinct_reason_from_natural_harm_for_treating_food_classes_differently:
  fixes produce difficultAnimal :: "'f"
    and availableWithLittleCare simpleChoice :: "'f \<Rightarrow> bool"
  assumes "availableWithLittleCare produce"
    "\<not> availableWithLittleCare difficultAnimal"
    "\<forall> f. simpleChoice f \<longleftrightarrow> availableWithLittleCare f"
  shows "(simpleChoice produce \<and> \<not> simpleChoice difficultAnimal) \<and> produce \<noteq> difficultAnimal"
  using assms by metis

lemma the_permission_to_eat_some_flesh_blocks_the_rule_that_a_food_must_inherit_the_ritual_status_of_its_material_origin:
  fixes flesh blood :: "'f"
    and derivesFrom :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and forbidden :: "'f \<Rightarrow> bool"
  assumes "derivesFrom flesh blood"
    "forbidden blood \<and> \<not> forbidden flesh"
  shows "\<not> (\<forall> a b. derivesFrom a b \<longrightarrow> forbidden b \<longrightarrow> forbidden a)"
  using assms by blast

lemma the_lack_of_sensation_after_death_excludes_harm_to_the_animal_without_alone_settling_the_moral_quality_of_the_living_agents_choice:
  fixes act :: "'a"
    and affectsAnimal inappropriate :: "'a \<Rightarrow> bool"
  assumes "\<not> affectsAnimal act"
    "\<forall> a. inappropriate a \<longrightarrow> affectsAnimal a"
  shows "\<not> inappropriate act"
  using assms by blast

lemma the_absence_of_suffering_in_a_dead_animal_does_not_exclude_a_judgment_concerning_the_compassion_of_the_living_agent:
  fixes choice :: "'a"
    and perceivedByAnimal expressesCruelDisposition hasMoralBearing :: "'a \<Rightarrow> bool"
  assumes "\<not> perceivedByAnimal choice"
    "expressesCruelDisposition choice"
    "\<forall> a. expressesCruelDisposition a \<longrightarrow> hasMoralBearing a"
  shows "(hasMoralBearing choice \<and> \<not> perceivedByAnimal choice) \<and> \<not> (\<forall> a. hasMoralBearing a \<longrightarrow> perceivedByAnimal a)"
  using assms by blast

lemma the_first_produce_of_a_tree_should_be_offered_under_the_objections_unqualified_extension_of_the_rule_about_firstborn_animals:
  fixes firstGrowth firstborn :: "'f"
    and first offered :: "'f \<Rightarrow> bool"
  assumes "first firstborn \<and> first firstGrowth"
    "offered firstborn"
    "\<forall> x y. first x \<longrightarrow> first y \<longrightarrow> offered x \<longrightarrow> offered y"
  shows "offered firstGrowth"
  using assms by blast

lemma the_fourth_year_gives_the_first_fruit_admitted_for_an_offering_although_it_is_not_the_first_year_of_growth:
  fixes first fourth fifth :: "'y"
    and produces consecrated availableForEating :: "'y \<Rightarrow> bool"
  assumes "produces first \<and> \<not> consecrated first"
    "produces fourth \<and> consecrated fourth \<and> \<not> availableForEating fourth"
    "availableForEating fifth"
  shows "(produces first \<and> consecrated fourth \<and> availableForEating fifth) \<and> first \<noteq> fourth \<and> fourth \<noteq> fifth"
  using assms by metis

lemma the_external_character_of_clothing_excludes_it_from_religious_regulation_only_under_a_rule_that_religious_acts_must_be_internal:
  fixes garment :: "'g"
    and external regulated :: "'g \<Rightarrow> bool"
  assumes "external garment"
    "\<forall> g. regulated g \<longrightarrow> \<not> external g"
  shows "\<not> regulated garment"
  using assms by blast

lemma an_external_garment_can_profess_a_peoples_allegiance_and_therefore_have_a_role_in_worship:
  fixes garment :: "'g"
    and visible distinguishes testifies relevant :: "'g \<Rightarrow> bool"
  assumes "visible garment \<and> distinguishes garment"
    "\<forall> g. distinguishes g \<longrightarrow> testifies g"
    "\<forall> g. testifies g \<longrightarrow> relevant g"
  shows "(visible garment \<and> relevant garment) \<and> \<not> (\<forall> g. visible g \<longrightarrow> \<not> relevant g)"
  using assms by blast

lemma an_internal_seat_of_memory_excludes_external_reminders_only_if_a_reminder_must_itself_be_the_bearer_of_memory:
  fixes fringe :: "'g"
    and bearsMemory canRemind :: "'g \<Rightarrow> bool"
  assumes "\<not> bearsMemory fringe"
    "\<forall> g. canRemind g \<longrightarrow> bearsMemory g"
  shows "\<not> canRemind fringe"
  using assms by blast

lemma a_visible_fringe_can_occasion_remembrance_without_itself_remembering_and_the_two_reports_of_the_contents_of_tefillin_have_distinct_scopes:
  fixes fringe :: "'g"
    and decalogue fourPassages :: "'t"
    and reminds bearsMemory :: "'g \<Rightarrow> bool"
    and jeromeDescription rabbinicPrescription :: "'t \<Rightarrow> bool"
  assumes "reminds fringe"
    "\<not> bearsMemory fringe"
    "jeromeDescription decalogue"
    "rabbinicPrescription fourPassages"
    "\<forall> t. rabbinicPrescription t \<longrightarrow> t = fourPassages"
    "decalogue \<noteq> fourPassages"
  shows "(reminds fringe \<and> \<not> bearsMemory fringe) \<and> (jeromeDescription decalogue \<and> rabbinicPrescription fourPassages) \<and> \<not> (\<forall> t. jeromeDescription t \<longrightarrow> rabbinicPrescription t)"
  using assms by metis

lemma the_inference_from_pauls_question_about_oxen_to_the_absence_of_any_divine_precept_on_them_requires_one_exhaustive_purpose:
  fixes oxRule :: "'r"
    and directConcernForAnimal ordered :: "'r \<Rightarrow> bool"
  assumes "\<not> directConcernForAnimal oxRule"
    "\<forall> r. ordered r \<longrightarrow> directConcernForAnimal r"
  shows "\<not> ordered oxRule"
  using assms by blast

lemma pity_exercised_toward_a_suffering_animal_can_train_pity_for_people_and_the_ox_text_can_also_ground_support_for_a_preacher:
  fixes oxRule :: "'r"
    and trainsPityForAnimals disposesHumanMercy figuresMinistry groundsSupport :: "'r \<Rightarrow> bool"
  assumes "trainsPityForAnimals oxRule"
    "\<forall> r. trainsPityForAnimals r \<longrightarrow> disposesHumanMercy r"
    "figuresMinistry oxRule"
    "\<forall> r. figuresMinistry r \<longrightarrow> groundsSupport r"
  shows "disposesHumanMercy oxRule \<and> groundsSupport oxRule"
  using assms by blast

lemma the_absence_of_a_clean_and_unclean_division_for_plants_excludes_rules_about_sowing_only_if_the_two_divisions_are_identical:
  fixes mixedSeed :: "'r"
    and concernsDiet regulatedCultivation :: "'r \<Rightarrow> bool"
  assumes "\<not> concernsDiet mixedSeed"
    "\<forall> r. regulatedCultivation r \<longrightarrow> concernsDiet r"
  shows "\<not> regulatedCultivation mixedSeed"
  using assms by blast

lemma a_rule_about_mixed_seed_can_address_the_signification_of_sowing_without_classifying_either_seed_as_unclean_food:
  fixes mixture :: "'r"
    and figuresTeaching distinguishesDoctrine classifiesAsFood :: "'r \<Rightarrow> bool"
  assumes "figuresTeaching mixture"
    "\<forall> r. figuresTeaching r \<longrightarrow> distinguishesDoctrine r"
    "\<not> classifiesAsFood mixture"
  shows "(distinguishesDoctrine mixture \<and> \<not> classifiesAsFood mixture) \<and> \<not> (\<forall> r. distinguishesDoctrine r \<longrightarrow> classifiesAsFood r)"
  using assms by blast

lemma human_control_over_inanimate_metal_does_not_entail_permission_to_keep_every_object_formed_from_it:
  fixes idolGold :: "'m"
    and controlled forbidden :: "'m \<Rightarrow> bool"
  assumes "controlled idolGold"
    "forbidden idolGold"
  shows "\<not> (\<forall> m. controlled m \<longrightarrow> \<not> forbidden m)"
  using assms by blast

lemma the_editorial_supplement_on_idol_gold_and_the_cleanliness_of_the_camp_supplies_two_distinct_reasons_for_the_two_commands_challenged:
  fixes gold camp :: "'r"
    and connectedToIdol signifiesHolyPresence restricted promotesFitness justified :: "'r \<Rightarrow> bool"
  assumes "connectedToIdol gold"
    "\<forall> r. connectedToIdol r \<longrightarrow> restricted r"
    "signifiesHolyPresence camp"
    "\<forall> r. signifiesHolyPresence r \<longrightarrow> promotesFitness r"
    "\<forall> r. restricted r \<or> promotesFitness r \<longrightarrow> justified r"
    "\<not> connectedToIdol camp"
  shows "(restricted gold \<and> justified gold) \<and> (promotesFitness camp \<and> justified camp) \<and> \<not> (\<forall> r. justified r \<longrightarrow> connectedToIdol r)"
  using assms by blast

lemma tobits_example_of_burying_the_dead_challenges_a_general_exclusion_of_funeral_rites_from_the_works_of_piety:
  fixes burial :: "'a"
    and praised pious :: "'a \<Rightarrow> bool"
  assumes "praised burial"
    "\<forall> a. praised a \<longrightarrow> pious a"
  shows "pious burial \<and> \<not> (\<forall> a. \<not> pious a)"
  using assms by blast

lemma continual_readiness_of_the_high_priest_and_the_periodic_service_of_other_priests_explain_the_different_funeral_exceptions_in_leviticus:
  fixes high lesser :: "'p"
    and alwaysReady mayAttendCloseKin :: "'p \<Rightarrow> bool"
  assumes "alwaysReady high"
    "\<forall> p. alwaysReady p \<longrightarrow> \<not> mayAttendCloseKin p"
    "mayAttendCloseKin lesser"
  shows "(\<not> mayAttendCloseKin high \<and> mayAttendCloseKin lesser) \<and> high \<noteq> lesser \<and> \<not> (\<forall> p. alwaysReady p)"
  using assms by metis

lemma a_differing_observance_can_have_an_intelligible_purpose_in_marking_the_people_addressed_in_deuteronomy_eighteen:
  fixes observance :: "'r"
    and differentiates directsToWorship hasPurpose :: "'r \<Rightarrow> bool"
  assumes "differentiates observance"
    "\<forall> r. differentiates r \<longrightarrow> directsToWorship r"
    "\<forall> r. directsToWorship r \<longrightarrow> hasPurpose r"
  shows "hasPurpose observance"
  using assms by blast

lemma a_common_observance_and_a_more_restricted_priestly_observance_can_both_figure_christian_life_while_differing_in_their_ancient_subject:
  fixes common priestly :: "'r"
    and concernsWholePeople concernsPriests servesWorship figuresChristianLife :: "'r \<Rightarrow> bool"
  assumes "concernsWholePeople common"
    "concernsPriests priestly \<and> \<not> concernsWholePeople priestly"
    "\<forall> r. concernsWholePeople r \<or> concernsPriests r \<longrightarrow> servesWorship r"
    "\<forall> r. servesWorship r \<longrightarrow> figuresChristianLife r"
  shows "(servesWorship common \<and> figuresChristianLife common) \<and> (servesWorship priestly \<and> figuresChristianLife priestly) \<and> common \<noteq> priestly"
  using assms by metis

end
