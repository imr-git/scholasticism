theory Aquinas_TheThirdDayTheCausalInstitutionOfPlantsAndTheirLaterGrowth
  imports Aquinas_TheGatheringOfWatersTheAppearanceOfLandAndTheOrderOfFormation
begin

lemma the_placement_of_animals_among_the_works_of_adornment_extends_to_plants_only_if_life_alone_controls_the_division:
  fixes plant animal :: "'kind"
    and living adorns :: "'kind \<Rightarrow> bool"
  assumes "living plant \<and> living animal \<and> adorns animal"
    "\<forall> x. living x \<longrightarrow> adorns x"
  shows "(adorns plant \<and> adorns animal) \<and> (\<not> adorns plant \<longrightarrow> \<not> (\<forall> x. living x \<longrightarrow> adorns x))"
  using assms by blast

lemma assigning_the_origin_of_every_thorn_to_the_curse_requires_identifying_its_first_existence_with_its_penal_role:
  fixes origin curse punishment :: "nat"
  assumes "3 < curse"
    "punishment = curse"
    "origin = punishment"
  shows "3 < origin \<and> origin \<noteq> 3"
  using assms by auto

lemma attachment_to_earth_gives_an_argument_from_minerals_to_plants_only_if_attachment_decides_mention:
  fixes plant stone :: "'kind"
    and attached mentioned :: "'kind \<Rightarrow> bool"
  assumes "attached plant \<and> attached stone"
    "\<not> mentioned stone"
    "\<forall> x y. attached x \<longrightarrow> attached y \<longrightarrow> (mentioned x \<longleftrightarrow> mentioned y)"
  shows "\<not> mentioned plant \<and> (mentioned plant \<longrightarrow> \<not> (\<forall> x y. attached x \<longrightarrow> attached y \<longrightarrow> (mentioned x \<longleftrightarrow> mentioned y)))"
  using assms by blast

lemma the_day_three_boundary_assigns_the_earths_bringing_forth_vegetation_to_that_day_without_resolving_its_mode:
  fixes bringingForth closing :: "'kind"
    and inUnitOf :: "'kind \<Rightarrow> nat"
    and sameWork :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sameWork bringingForth closing"
    "inUnitOf closing = 3"
    "\<forall> x y. sameWork x y \<longrightarrow> inUnitOf x = inUnitOf y"
  shows "inUnitOf bringingForth = 3 \<and> inUnitOf bringingForth = inUnitOf closing"
  using assms by simp

lemma exposing_the_land_remedies_its_concealment_while_vegetation_supplies_a_second_perfection:
  fixes bare clothed :: "'kind"
    and visible vegetated :: "'kind \<Rightarrow> bool"
  assumes "visible bare \<and> \<not> vegetated bare"
    "vegetated clothed \<and> visible clothed"
  shows "(visible bare \<and> visible clothed \<and> bare \<noteq> clothed) \<and> \<not> (\<forall> x. visible x \<longrightarrow> vegetated x)"
  using assms by blast

lemma a_power_present_in_the_earth_before_sprouting_satisfies_augustines_causal_reading_of_genesis_one_and_two:
  fixes power plant :: "'kind"
    and bestowed onThird sprouts causallyPresent alreadySprouted :: "'kind \<Rightarrow> bool"
    and source :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "onThird power"
    "\<forall> x. onThird x \<longrightarrow> bestowed x"
    "source power plant"
    "\<forall> x y. bestowed x \<longrightarrow> source x y \<longrightarrow> causallyPresent y"
    "sprouts plant"
    "\<not> alreadySprouted plant"
  shows "(causallyPresent plant \<and> sprouts plant \<and> \<not> alreadySprouted plant) \<and> \<not> (\<forall> x. causallyPresent x \<longrightarrow> alreadySprouted x)"
  proof -
  note h = causal_institution_is_distinct_from_actual_germination[where seedPower=power and plant=plant and bestowed=bestowed and onThird=onThird and germinatesLater=sprouts and sourceOf=source and causallyPresent=causallyPresent, OF assms(1,2,3,4,5)]
  show ?thesis using h assms(6) by blast
qed

lemma rest_from_instituting_a_new_kind_can_coexist_with_continuing_to_govern_its_propagation:
  fixes germination :: "'kind"
    and occurs governed newlyInstituted :: "'kind \<Rightarrow> bool"
  assumes "occurs germination \<and> governed germination"
    "\<forall> x. occurs x \<longrightarrow> \<not> newlyInstituted x"
  shows "(governed germination \<and> \<not> newlyInstituted germination) \<and> \<not> (\<forall> x. governed x \<longrightarrow> newlyInstituted x)"
  using assms by blast

lemma first_actual_plants_of_a_kind_can_precede_their_seed_propagated_descendants_under_the_other_exposition:
  fixes parent offspring :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and arose :: "'person \<Rightarrow> nat"
    and propagates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "arose parent < arose offspring"
    "propagates parent offspring"
    "\<forall> x y. propagates x y \<longrightarrow> species x = species y"
  shows "(species parent = species offspring \<and> parent \<noteq> offspring) \<and> \<not> (\<forall> x y. species x = species y \<longrightarrow> arose x = arose y)"
  using assms by (metis less_irrefl)

lemma a_rooted_plant_can_be_alive_without_displaying_the_motion_and_sensation_that_mark_animals_to_an_observer:
  fixes plant animal :: "'kind"
    and alive moves senses rooted :: "'kind \<Rightarrow> bool"
  assumes "alive plant \<and> rooted plant \<and> \<not> moves plant \<and> \<not> senses plant"
    "alive animal \<and> moves animal \<and> senses animal"
  shows "(alive plant \<and> rooted plant \<and> plant \<noteq> animal) \<and> \<not> (\<forall> x. alive x \<longrightarrow> moves x \<or> senses x)"
  using assms by blast

lemma the_thorns_in_a_cultivated_field_can_become_penal_for_a_person_without_the_first_creation_of_their_kind_at_the_fall:
  fixes innocence fall :: "'kind"
    and kindPresent penalForFarmer :: "'kind \<Rightarrow> bool"
  assumes "kindPresent innocence"
    "\<not> penalForFarmer innocence"
    "penalForFarmer fall"
    "kindPresent fall"
  shows "(innocence \<noteq> fall \<and> \<not> (\<forall> t. kindPresent t \<longrightarrow> penalForFarmer t)) \<and> (kindPresent fall \<and> penalForFarmer fall)"
  proof -
  note h = becoming_harmful_after_the_fall_does_not_date_the_creation_of_the_animal[where innocence=innocence and fallen=fall and existsAt=kindPresent and harmful=penalForFarmer, OF assms(1,2,3)]
  show ?thesis using h assms(3,4) by blast
qed

lemma plants_and_minerals_differ_as_visible_works_even_when_both_are_attached_to_earth:
  fixes plant mineral :: "'kind"
    and attached visibleFormation visiblyDistinct named :: "'kind \<Rightarrow> bool"
  assumes "attached plant \<and> attached mineral"
    "visibleFormation plant \<and> visiblyDistinct plant"
    "\<not> visibleFormation mineral \<and> \<not> visiblyDistinct mineral"
    "\<forall> x. named x \<longleftrightarrow> visibleFormation x \<and> visiblyDistinct x"
  shows "(named plant \<and> \<not> named mineral) \<and> \<not> (\<forall> x y. attached x \<longrightarrow> attached y \<longrightarrow> (named x \<longleftrightarrow> named y))"
  using assms by blast

end
