theory Aquinas_AFirstActualityItsPowersAndTheMindThatKnowsItself
  imports Aquinas_TheWholeSoulInTheWholeBodyAndInEachLivingPart Lombard_Created_Vestige_Arguments
begin

lemma identifying_three_faculties_from_a_common_life_requires_the_sameness_of_essence_to_determine_the_relation_named:
  fixes memory understanding will :: "'person"
    and life :: "'person \<Rightarrow> 'kind"
  assumes "life memory = life understanding \<and> life understanding = life will"
    "\<forall> p q. life p = life q \<longrightarrow> p = q"
  shows "(memory = understanding \<and> understanding = will) \<and> memory = will"
  using assms by metis

lemma the_lower_status_of_prime_matter_gives_the_soul_identity_with_its_power_only_if_that_identity_increases_with_rank:
  fixes matter soul :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and equalsPotency :: "'kind \<Rightarrow> bool"
  assumes "equalsPotency matter"
    "rank matter < rank soul"
    "\<forall> x y. equalsPotency x \<longrightarrow> rank x < rank y \<longrightarrow> equalsPotency y"
  shows "equalsPotency soul \<and> matter \<noteq> soul"
  using assms by (metis less_irrefl)

lemma the_ungraded_nature_of_a_substantial_form_would_entail_identity_with_its_power_only_if_the_argument_transfers_identity_upward:
  fixes heat soul :: "'kind"
    and graded isOwnStrength :: "'kind \<Rightarrow> bool"
  assumes "graded heat \<and> isOwnStrength heat"
    "\<not> graded soul"
    "\<forall> x y. graded x \<longrightarrow> isOwnStrength x \<longrightarrow> \<not> graded y \<longrightarrow> isOwnStrength y"
  shows "isOwnStrength soul \<and> heat \<noteq> soul"
  using assms by metis

lemma identifying_every_principle_by_which_we_act_would_collapse_the_first_and_proximate_principles_of_sight:
  fixes soul sight :: "'person"
    and seeing :: "'kind"
    and byWhich :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "byWhich soul seeing"
    "byWhich sight seeing"
    "\<forall> x y e. byWhich x e \<longrightarrow> byWhich y e \<longrightarrow> x = y"
  shows "soul = sight \<and> (\<forall> p. byWhich p seeing \<longrightarrow> p = soul)"
  using assms by blast

lemma love_of_another_person_rules_out_treating_its_objects_as_one_colored_body_bounds_its_own_individual_color:
  fixes mind neighbor :: "'kind"
    and loves :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "loves mind mind"
    "loves mind neighbor"
    "neighbor \<noteq> mind"
  shows "(\<exists> x. loves mind x \<and> x \<noteq> mind) \<and> \<not> (\<forall> x. loves mind x \<longrightarrow> x = mind) \<and> (\<exists> x y. loves mind x \<and> loves mind y \<and> x \<noteq> y)"
  using assms by blast

lemma to_rule_out_any_added_power_by_the_souls_immateriality_one_must_rule_out_any_accidental_subject_among_immaterial_forms:
  fixes soul :: "'person"
    and faculty :: "'kind"
    and immaterial :: "'person \<Rightarrow> bool"
    and received externalPower :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "immaterial soul"
    "\<forall> s f. immaterial s \<longrightarrow> \<not> received s f"
    "\<forall> s f. externalPower s f \<longrightarrow> received s f"
  shows "\<not> received soul faculty \<and> \<not> externalPower soul faculty"
  using assms by blast

lemma the_use_of_rational_in_a_definition_would_make_the_power_essential_if_the_power_itself_constituted_the_specific_difference:
  fixes reason :: "'kind"
    and constitutesDifference accident essential :: "'kind \<Rightarrow> bool"
  assumes "constitutesDifference reason"
    "\<forall> f. constitutesDifference f \<longrightarrow> \<not> accident f"
    "\<forall> f. essential f \<or> accident f"
  shows "essential reason \<and> \<not> accident reason"
  using assms by blast

lemma the_distinction_between_essence_power_and_exercise_reaches_a_human_soul_given_the_additional_premise_about_created_spirits:
  fixes spirit human :: "'person"
    and essence power operation :: "'person \<Rightarrow> 'kind"
    and inScope :: "'person \<Rightarrow> bool"
  assumes "inScope spirit"
    "inScope human"
    "\<forall> s. inScope s \<longrightarrow> essence s \<noteq> power s \<and> power s \<noteq> operation s"
  shows "(essence spirit \<noteq> power spirit \<and> power spirit \<noteq> operation spirit) \<and> (essence human \<noteq> power human \<and> power human \<noteq> operation human)"
  using assms by blast

lemma a_power_specified_by_an_operation_outside_the_category_of_substance_cannot_be_the_substantial_essence:
  fixes essence power :: "'person"
    and operation :: "'kind"
    and substantial :: "'person \<Rightarrow> bool"
    and substantialAct :: "'kind \<Rightarrow> bool"
    and orderedTo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "substantial essence"
    "\<not> substantialAct operation"
    "orderedTo power operation"
    "\<forall> p e. orderedTo p e \<longrightarrow> (substantial p \<longleftrightarrow> substantialAct e)"
  shows "(\<not> substantial power \<and> essence \<noteq> power) \<and> \<not> (\<forall> p. orderedTo p operation \<longrightarrow> substantial p)"
  using assms by metis

lemma a_living_sleeper_with_sight_available_but_unexercised_distinguishes_the_first_actuality_from_the_immediate_principle_of_seeing:
  fixes soul sight :: "'person"
    and sleeper :: "'kind"
    and presentIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and seeing :: "'kind \<Rightarrow> bool"
  assumes "presentIn soul sleeper"
    "presentIn sight sleeper"
    "\<not> seeing sleeper"
    "soul = sight \<longrightarrow> (\<forall> x. presentIn soul x \<longrightarrow> seeing x)"
  shows "soul \<noteq> sight \<and> (presentIn soul sleeper \<and> presentIn sight sleeper \<and> \<not> seeing sleeper) \<and> \<not> (\<forall> x. presentIn sight x \<longrightarrow> seeing x)"
  proof -
  note h = a_living_subject_can_lack_a_second_actuality[where soul=soul and sight=sight and sleeper=sleeper and presentIn=presentIn and seeing=seeing, OF assms(1,3,4)]
  show ?thesis using h assms by blast
qed

lemma self_knowledge_and_self_love_can_have_the_very_same_substantial_object_while_their_relations_differ:
  fixes self other :: "'kind"
    and known loved :: "'kind \<Rightarrow> bool"
  assumes "known self \<and> loved self"
    "known other \<and> \<not> loved other"
  shows "(known self \<and> loved self) \<and> \<not> (\<forall> x. known x \<longleftrightarrow> loved x) \<and> self \<noteq> other"
  using assms by metis

lemma a_universal_whole_an_integral_whole_and_a_whole_of_power_differ_in_which_completenesses_belong_to_a_part:
  fixes universal integral potential :: "'kind"
    and essenceComplete powerComplete :: "'kind \<Rightarrow> bool"
  assumes "essenceComplete universal \<and> powerComplete universal"
    "\<not> essenceComplete integral \<and> \<not> powerComplete integral"
    "essenceComplete potential \<and> \<not> powerComplete potential"
  shows "(universal \<noteq> integral \<and> universal \<noteq> potential \<and> potential \<noteq> integral) \<and> \<not> (\<forall> x. essenceComplete x \<longrightarrow> powerComplete x)"
  using assms by metis

lemma prime_matters_capacity_for_substantial_form_and_the_souls_capacity_for_an_operation_have_different_specifying_acts:
  fixes matter faculty :: "'person"
    and being thinking :: "'kind"
    and actOf :: "'person \<Rightarrow> 'kind"
    and substantial :: "'kind \<Rightarrow> bool"
  assumes "actOf matter = being"
    "actOf faculty = thinking"
    "substantial being \<and> \<not> substantial thinking"
  shows "(matter \<noteq> faculty \<and> being \<noteq> thinking) \<and> \<not> (\<forall> p q. actOf p = actOf q)"
  proof -
  note h = receptivity_for_substantial_being_and_capacity_for_an_accidental_operation_are_different_as_specified_by_their_acts[where materialPotency=matter and operativePower=faculty and substantialBeing=being and intellectualAct=thinking and properAct=actOf and substantial=substantial, OF assms]
  show ?thesis using h assms by metis
qed

lemma the_composite_exists_by_its_substantial_form_and_acts_through_a_power_which_depends_on_that_form:
  fixes first second :: "'kind"
    and isFire :: "'kind \<Rightarrow> bool"
    and heat :: "'kind \<Rightarrow> nat"
  assumes "isFire first \<and> isFire second"
    "heat first < heat second"
  shows "(isFire first \<and> isFire second \<and> heat first \<noteq> heat second) \<and> \<not> (\<forall> x y. isFire x \<longrightarrow> isFire y \<longrightarrow> heat x = heat y)"
  using assms by (metis less_irrefl)

lemma a_substantial_first_principle_of_seeing_can_ground_its_distinct_proximate_principle:
  fixes soul vision :: "'person"
    and seeing :: "'kind"
    and grounded :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and first proximate :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "proximate vision seeing"
    "grounded vision soul"
    "\<forall> x y e. grounded x y \<longrightarrow> proximate x e \<longrightarrow> first y e"
    "vision \<noteq> soul"
  shows "(first soul seeing \<and> proximate vision seeing) \<and> \<not> (\<forall> x y. first x seeing \<longrightarrow> proximate y seeing \<longrightarrow> y = x)"
  using assms by blast

lemma a_natural_property_outside_the_essence_can_be_an_accident_as_a_category_and_fail_to_be_an_accident_among_the_five_predicables:
  fixes power :: "'kind"
    and inSubject essential follows categoryAccident predicableAccident :: "'kind \<Rightarrow> bool"
  assumes "inSubject power \<and> \<not> essential power \<and> follows power"
    "\<forall> x. categoryAccident x \<longleftrightarrow> inSubject x"
    "\<forall> x. predicableAccident x \<longleftrightarrow> \<not> essential x \<and> \<not> follows x"
  shows "(categoryAccident power \<and> \<not> predicableAccident power) \<and> \<not> (\<forall> x. categoryAccident x \<longrightarrow> predicableAccident x)"
  using assms by blast

lemma one_act_of_love_can_have_an_external_object_while_the_lover_remains_its_subject:
  fixes lover other :: "'person"
    and act :: "'kind"
    and subjectOf :: "'kind \<Rightarrow> 'person"
    and lovesBy :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "subjectOf act = lover"
    "lovesBy act lover \<and> lovesBy act other"
    "lover \<noteq> other"
  shows "(lovesBy act other \<and> subjectOf act \<noteq> other) \<and> \<not> (\<forall> e x. lovesBy e x \<longrightarrow> subjectOf e = x)"
  using assms by metis

lemma an_immaterial_soul_with_receptivity_differs_from_pure_act_in_its_capacity_to_be_a_subject_of_a_property:
  fixes god soul :: "'person"
    and power :: "'kind"
    and immaterial pure receptive :: "'person \<Rightarrow> bool"
    and subjectOf :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "immaterial god \<and> immaterial soul"
    "pure god"
    "\<forall> x. pure x \<longrightarrow> \<not> receptive x"
    "\<forall> x f. subjectOf x f \<longrightarrow> receptive x"
    "subjectOf soul power"
  shows "(\<not> subjectOf god power \<and> receptive soul) \<and> god \<noteq> soul \<and> \<not> (\<forall> x f. immaterial x \<longrightarrow> \<not> subjectOf x f)"
  proof -
  note h = two_immaterial_forms_can_differ_as_subjects_of_accidents_when_only_one_is_pure_actuality[where god=god and angel=soul and faculty=power and immaterial=immaterial and pure=pure and receptive=receptive and subjectOf=subjectOf, OF assms]
  show ?thesis using h assms by metis
qed

lemma a_power_can_identify_an_unobserved_specific_difference_without_being_what_constitutes_that_difference:
  fixes reason rationalForm :: "'kind"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and constitutes :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. bears p reason \<longleftrightarrow> bears p rationalForm"
    "constitutes rationalForm \<and> \<not> constitutes reason"
  shows "(\<forall> p. bears p reason \<longleftrightarrow> bears p rationalForm) \<and> reason \<noteq> rationalForm \<and> \<not> (\<forall> x y. (\<forall> p. bears p x \<longleftrightarrow> bears p y) \<longrightarrow> (constitutes x \<longleftrightarrow> constitutes y))"
  using assms by metis

lemma the_three_relative_names_can_be_distinguished_under_the_same_essential_description_of_the_one_mind:
  fixes memory intellect will :: "'person"
    and mind :: "'kind"
    and bearer role :: "'person \<Rightarrow> 'kind"
  assumes "bearer memory = mind"
    "bearer intellect = mind"
    "bearer will = mind"
    "role memory \<noteq> role intellect"
    "role memory \<noteq> role will"
    "role intellect \<noteq> role will"
  shows "(bearer memory = bearer intellect \<and> bearer intellect = bearer will) \<and> (memory \<noteq> intellect \<and> memory \<noteq> will \<and> intellect \<noteq> will) \<and> \<not> (\<forall> x y. bearer x = bearer y \<longrightarrow> x = y)"
  proof -
  note h = three_relative_descriptions_of_one_mind_do_not_identify_the_powers_by_which_it_remembers_understands_and_wills[where memory=memory and intellect=intellect and will=will and mind=mind and bearer=bearer and role=role, OF assms]
  show ?thesis using h by blast
qed

lemma extending_one_act_to_several_objects_does_not_transfer_a_particular_color_from_its_bearer_to_those_objects:
  fixes self other :: "'person"
    and color love knowledge :: "'kind"
    and inheres reaches :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "self \<noteq> other"
    "inheres color self"
    "\<forall> x y. inheres color x \<longrightarrow> inheres color y \<longrightarrow> x = y"
    "reaches love self"
    "reaches love other"
    "reaches knowledge self"
    "reaches knowledge other"
  shows "(reaches love other \<and> reaches knowledge other \<and> \<not> inheres color other) \<and> \<not> (\<forall> x. reaches love x \<longrightarrow> inheres color x) \<and> \<not> (\<forall> x. reaches knowledge x \<longrightarrow> inheres color x)"
  proof -
  note h = the_capacity_to_know_or_love_another_extends_beyond_the_bearer_in_a_different_sense_from_a_colour_belonging_to_two_bodies[where self=self and other=other and color=color and love=love and knowledge=knowledge and inheres=inheres and reaches=reaches, OF assms]
  show ?thesis using h assms by blast
qed

end
