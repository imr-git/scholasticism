theory The_Beneficiary_Of_Grace_And_The_Cooperation_Of_The_Will
  imports Lombard_Grace_Virtue_And_Exercise_Arguments Divine_Favor_The_Gift_And_Its_Subject Moral_Grace_Divisions
begin

lemma the_priority_of_divine_favor_to_its_gift_excludes_only_the_gift_as_an_efficient_cause_of_that_favor:
  fixes favor gift :: "'e"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and makesAcceptable :: "'e \<Rightarrow> bool"
  assumes "causes favor gift"
    "\<forall> a b. causes a b \<longrightarrow> \<not> causes b a"
    "\<forall> e. makesAcceptable e \<longrightarrow> causes e favor"
  shows "\<not> makesAcceptable gift"
  using assms by blast

lemma a_gift_can_formally_make_the_recipient_acceptable_while_the_prior_favor_remains_its_efficient_cause:
  fixes grace :: "'g"
    and disciple :: "'p"
    and given forms :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and fitForInheritance :: "'p \<Rightarrow> bool"
    and earnsPriorFavor :: "'g \<Rightarrow> bool"
  assumes "given grace disciple"
    "forms grace disciple"
    "\<forall> g p. forms g p \<longrightarrow> fitForInheritance p"
    "\<not> earnsPriorFavor grace"
  shows "(given grace disciple \<and> fitForInheritance disciple) \<and> \<not> (\<forall> g p. forms g p \<longrightarrow> earnsPriorFavor g)"
  using assms by blast

lemma nature_without_antecedent_merit_refutes_the_use_of_unmerited_alone_as_a_difference_of_grace:
  fixes reason :: "'g"
    and precededByMerit grace :: "'g \<Rightarrow> bool"
  assumes "\<not> precededByMerit reason"
    "\<not> grace reason"
  shows "\<not> (\<forall> g. \<not> precededByMerit g \<longrightarrow> grace g)"
  using assms by blast

lemma a_natural_endowment_and_a_supernatural_gift_can_both_be_unearned_while_only_one_exceeds_what_belongs_to_the_species:
  fixes reason elevatedGift :: "'g"
    and dueToMerit dueToNature :: "'g \<Rightarrow> bool"
  assumes "dueToNature reason \<and> \<not> dueToMerit reason"
    "\<not> dueToNature elevatedGift \<and> \<not> dueToMerit elevatedGift"
  shows "(\<not> dueToMerit reason \<and> \<not> dueToMerit elevatedGift) \<and> reason \<noteq> elevatedGift \<and> \<not> (\<forall> g. \<not> dueToMerit g \<longrightarrow> \<not> dueToNature g)"
  using assms by metis

lemma pauls_freely_justified_recipient_is_a_counterexample_to_making_free_bestowal_and_sanctification_opposite_properties:
  fixes gift :: "'g"
    and gratuitous sanctifying :: "'g \<Rightarrow> bool"
  assumes "gratuitous gift \<and> sanctifying gift"
  shows "\<not> (\<forall> g. gratuitous g \<longrightarrow> \<not> sanctifying g)"
  using assms by blast

lemma the_common_name_is_retained_for_a_free_gift_whose_purpose_is_not_the_bearers_sanctification:
  fixes gift :: "'g"
    and freelyGiven makesBearerHoly specialClass :: "'g \<Rightarrow> bool"
  assumes "freelyGiven gift"
    "\<not> makesBearerHoly gift"
    "\<forall> g. specialClass g \<longleftrightarrow> freelyGiven g \<and> \<not> makesBearerHoly g"
  shows "specialClass gift \<and> (\<forall> g. makesBearerHoly g \<longrightarrow> \<not> specialClass g)"
  using assms by blast

lemma the_pauline_claim_about_works_applies_to_both_a_gift_that_sanctifies_its_recipient_and_one_that_only_serves_another:
  fixes adoption ministry :: "'g"
    and earned makesAcceptable :: "'g \<Rightarrow> bool"
  assumes "makesAcceptable adoption \<and> \<not> earned adoption"
    "\<not> makesAcceptable ministry \<and> \<not> earned ministry"
  shows "(\<not> earned adoption \<and> \<not> earned ministry) \<and> adoption \<noteq> ministry"
  using assms by metis

lemma the_manifestation_given_to_a_minister_for_anothers_good_has_an_office_distinct_from_uniting_its_own_bearer_to_god:
  fixes gift :: "'g"
    and bearer beneficiary :: "'g \<Rightarrow> 'p"
    and assists :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and sanctifiesByOffice :: "'g \<Rightarrow> bool"
  assumes "beneficiary gift \<noteq> bearer gift"
    "assists (bearer gift) (beneficiary gift)"
    "\<forall> g. sanctifiesByOffice g \<longrightarrow> beneficiary g = bearer g"
  shows "assists (bearer gift) (beneficiary gift) \<and> \<not> sanctifiesByOffice gift"
proof -
  note office = a_gift_for_anothers_benefit_does_not_of_itself_justify_its_recipient[where bearer=bearer and beneficiary=beneficiary and sanctifiesBearerByOffice=sanctifiesByOffice and gift=gift, OF assms(1,3)]
  from assms(2) office show ?thesis by (rule conjI)
qed

lemma a_quality_cannot_operate_on_its_subject_if_operation_is_identified_exclusively_with_efficient_action:
  fixes grace :: "'g"
    and accident efficientInSubject operating :: "'g \<Rightarrow> bool"
  assumes "accident grace"
    "\<forall> g. accident g \<longrightarrow> \<not> efficientInSubject g"
    "\<forall> g. operating g \<longrightarrow> efficientInSubject g"
  shows "\<not> operating grace"
  using assms by blast

lemma the_formal_operation_of_a_quality_does_not_require_that_its_subject_efficiently_act_upon_itself:
  fixes surface :: "'s"
    and whiteness :: "'f"
    and has :: "'s \<Rightarrow> 'f \<Rightarrow> bool"
    and white selfEfficient :: "'s \<Rightarrow> bool"
  assumes "has surface whiteness"
    "\<forall> s. has s whiteness \<longrightarrow> white s"
    "\<not> selfEfficient surface"
  shows "white surface \<and> \<not> (\<forall> s. has s whiteness \<longrightarrow> selfEfficient s)"
by (rule justice_makes_its_bearer_just_by_formal_attribution_without_a_second_efficient_action_by_the_bearer[where soul=surface and justice=whiteness and has=has and just=white and selfEfficient=selfEfficient, OF assms])

lemma creation_without_our_consent_and_justification_with_it_are_compatible_with_both_being_works_of_god:
  fixes disciple :: "'p"
    and justified consents operatedWithoutChoice :: "'p \<Rightarrow> bool"
  assumes "justified disciple"
    "\<forall> p. justified p \<longrightarrow> consents p"
    "\<forall> p. consents p \<longrightarrow> \<not> operatedWithoutChoice p"
  shows "consents disciple \<and> \<not> operatedWithoutChoice disciple"
  using assms by blast

lemma consent_can_be_an_actual_part_of_justification_and_an_effect_of_grace_without_coming_before_its_cause:
  fixes grace consent :: "'e"
    and explains :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and occurs :: "'e \<Rightarrow> bool"
  assumes "occurs consent"
    "explains grace consent"
    "\<forall> x y. explains x y \<longrightarrow> \<not> explains y x"
  shows "occurs consent \<and> \<not> explains consent grace"
  using assms by blast

lemma romans_nine_excludes_the_title_of_cooperator_for_the_principal_cause_only_under_a_rule_equating_cooperation_with_subordination:
  fixes grace will :: "'a"
    and principal aids :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "principal grace will"
    "\<forall> a b. aids a b \<longrightarrow> \<not> principal a b"
  shows "\<not> aids grace will"
  using assms by blast

lemma an_agent_that_gives_the_will_its_end_can_help_the_willing_person_attain_that_end_without_losing_priority:
  fixes disciple :: "'p"
    and good :: "'e"
    and movedToWill wills helpedToAct :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "movedToWill disciple good"
    "\<forall> p e. movedToWill p e \<longrightarrow> wills p e"
    "\<forall> p e. wills p e \<longrightarrow> helpedToAct p e"
  shows "wills disciple good \<and> helpedToAct disciple good"
  using assms by blast

lemma one_subject_named_both_operating_and_cooperating_refutes_the_assumption_that_the_division_separates_two_gifts:
  fixes grace :: "'g"
    and operates cooperates :: "'g \<Rightarrow> bool"
  assumes "operates grace \<and> cooperates grace"
  shows "\<not> (\<forall> g. operates g \<longrightarrow> \<not> cooperates g)"
  using assms by blast

lemma one_gift_under_two_names_does_not_make_the_preparation_of_the_will_identical_to_assisting_its_exercise:
  fixes gift :: "'g"
    and early later :: "'s"
    and prepares assists :: "'g \<Rightarrow> 's \<Rightarrow> bool"
    and acts :: "'s \<Rightarrow> bool"
  assumes "prepares gift early"
    "assists gift later"
    "\<not> acts early"
    "acts later"
  shows "(\<exists> g. prepares g early \<and> assists g later) \<and> early \<noteq> later"
proof -
  note two = one_gift_may_have_distinct_preparatory_and_cooperative_effects[where gift=gift and early=early and later=later and prepares=prepares and assists=assists and acts=acts, OF assms]
  from two show ?thesis by blast
qed

lemma peters_willingness_before_the_denial_and_his_later_fulfillment_distinguish_the_beginning_from_the_perfection_of_love:
  fixes promise witness :: "'t"
    and willingLove fulfills assisted :: "'t \<Rightarrow> bool"
  assumes "willingLove promise \<and> \<not> fulfills promise"
    "fulfills witness \<and> assisted witness"
  shows "(willingLove promise \<and> assisted witness) \<and> promise \<noteq> witness \<and> \<not> (\<forall> t. willingLove t \<longrightarrow> fulfills t)"
  using assms by metis

lemma the_one_habitual_gift_heals_and_supports_meritorious_action_while_in_actual_motion_the_will_is_moved_and_then_commands:
  fixes grace :: "'g"
    and disciple :: "'p"
    and heals supports operative cooperative :: "'g \<Rightarrow> bool"
    and wills commands helpedToExecute :: "'p \<Rightarrow> bool"
  assumes "heals grace \<and> supports grace"
    "\<forall> g. heals g \<longrightarrow> operative g"
    "\<forall> g. supports g \<longrightarrow> cooperative g"
    "wills disciple \<and> commands disciple"
    "\<forall> p. wills p \<longrightarrow> commands p \<longrightarrow> helpedToExecute p"
  shows "(operative grace \<and> cooperative grace) \<and> (commands disciple \<and> helpedToExecute disciple)"
proof -
  note names = one_habitual_gift_can_operate_and_cooperate_under_different_effects[where heals=heals and supportsFreeWork=supports and operative=operative and cooperative=cooperative and grace=grace, OF assms(1-3)]
  from names assms(4,5) show ?thesis by blast
qed

end
