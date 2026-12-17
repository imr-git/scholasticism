theory The_Institutor_At_The_Supper_And_The_Two_Occasions_Of_Judass_Bread
  imports The_Precept_Its_Occasions_And_The_Wholeness_Of_The_Gift
begin

lemma the_argument_from_gospel_silence_requires_an_express_report_as_the_only_warrant_for_asserting_a_deed:
  fixes deed :: "'a"
    and expresslyReported assertible :: "'a \<Rightarrow> bool"
  assumes "\<not> expresslyReported deed"
    "\<forall> a. assertible a \<longrightarrow> expresslyReported a"
  shows "\<not> assertible deed"
  using assms by blast

lemma the_reading_of_took_as_including_eating_depends_on_the_shared_mode_of_the_institutors_act_and_his_instruction:
  fixes institutor disciples :: "'a"
    and eating :: "'m"
    and mode :: "'a \<Rightarrow> 'm"
  assumes "mode disciples = eating"
    "mode institutor = mode disciples"
  shows "mode institutor = eating"
  using assms by metis

lemma an_impossibility_of_local_self_containment_excludes_christ_receiving_his_body_only_if_every_mode_of_reception_implies_that_containment:
  fixes christ :: "'p"
    and receivesItself locatedInItself :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receivesItself p \<longrightarrow> locatedInItself p"
    "\<not> locatedInItself christ"
  shows "\<not> receivesItself christ"
  using assms by blast

lemma the_place_of_species_held_in_christs_hand_can_determine_a_sacramental_presence_without_his_own_dimensions_being_inside_that_hand:
  fixes hand :: "'l"
    and containsSpecies sacramentalPresence properContainment :: "'l \<Rightarrow> bool"
  assumes "containsSpecies hand"
    "\<forall> l. containsSpecies l \<longrightarrow> sacramentalPresence l"
    "\<not> properContainment hand"
  shows "(sacramentalPresence hand \<and> \<not> properContainment hand) \<and> \<not> (\<forall> l. sacramentalPresence l \<longrightarrow> properContainment l)"
  using assms by blast

lemma excluding_growth_in_grace_would_exclude_every_complete_reception_only_if_growth_were_the_only_spiritual_fruit:
  fixes christ :: "'p"
    and gains spiritual perfectUse :: "'p \<Rightarrow> bool"
  assumes "\<not> gains christ"
    "\<forall> p. spiritual p \<longrightarrow> gains p"
    "\<forall> p. perfectUse p \<longrightarrow> spiritual p"
  shows "\<not> perfectUse christ"
  using assms by blast

lemma actual_delight_at_the_institution_supplies_a_spiritual_effect_compatible_with_no_increase_in_christs_habitual_grace:
  fixes christ :: "'p"
    and receives delights grows spiritual :: "'p \<Rightarrow> bool"
  assumes "receives christ"
    "delights christ"
    "\<not> grows christ"
    "\<forall> p. delights p \<longrightarrow> spiritual p"
  shows "(receives christ \<and> spiritual christ) \<and> \<not> (\<forall> p. spiritual p \<longrightarrow> grows p)"
  using assms by blast

lemma jeromes_description_of_the_same_person_as_guest_and_food_allows_the_two_roles_at_one_supper:
  fixes christ :: "'p"
    and guest food :: "'p \<Rightarrow> bool"
  assumes "guest christ \<and> food christ"
  shows "(\<exists> p. guest p \<and> food p) \<and> \<not> (\<forall> p. guest p \<longrightarrow> \<not> food p)"
  using assms by blast

lemma the_example_of_doing_before_teaching_applies_to_christs_instituting_a_rite_that_he_enjoins_upon_others:
  fixes christ :: "'p"
    and meal :: "'a"
    and enjoins exemplifies practices :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and earlierThanDisciples :: "'a \<Rightarrow> bool"
  assumes "enjoins christ meal"
    "\<forall> a. enjoins christ a \<longrightarrow> exemplifies christ a"
    "\<forall> p a. exemplifies p a \<longrightarrow> practices p a"
    "\<forall> a. exemplifies christ a \<longrightarrow> earlierThanDisciples a"
  shows "practices christ meal \<and> earlierThanDisciples meal"
proof -
  have received: "practices christ meal"
    by (rule christs_prior_example_extends_the_rule_of_doing_before_teaching_to_his_own_reception[where christ=christ and communion=meal and enjoins=enjoins and givesExample=exemplifies and practices=practices, OF assms(1-3)])
  from received assms(1,2,4) show ?thesis by blast
qed

lemma hilarys_conclusion_about_judas_follows_if_every_person_served_at_the_supper_is_unconditionally_a_future_guest:
  fixes judas :: "'p"
    and served futureGuest :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. served p \<longrightarrow> futureGuest p"
    "\<not> futureGuest judas"
  shows "\<not> served judas"
  using assms by blast

lemma a_genuine_offer_to_a_member_of_the_group_can_coexist_with_its_repudiation_by_that_member:
  fixes judas :: "'p"
    and addressed offered refuses joins :: "'p \<Rightarrow> bool"
  assumes "addressed judas"
    "\<forall> p. addressed p \<longrightarrow> offered p"
    "refuses judas"
    "\<forall> p. refuses p \<longrightarrow> \<not> joins p"
  shows "(offered judas \<and> \<not> joins judas) \<and> \<not> (\<forall> p. offered p \<longrightarrow> joins p)"
  using assms by blast

lemma applying_matthews_prohibition_to_judas_solely_from_christs_knowledge_of_his_fault_requires_ignoring_the_mode_of_that_knowledge:
  fixes judas :: "'p"
    and known withinBan receives :: "'p \<Rightarrow> bool"
  assumes "known judas"
    "\<forall> p. known p \<longrightarrow> withinBan p"
    "\<forall> p. withinBan p \<longrightarrow> \<not> receives p"
  shows "\<not> receives judas"
  using assms by blast

lemma christs_knowledge_of_treachery_supplies_no_precedent_for_a_public_refusal_without_public_evidence:
  fixes judas :: "'p"
    and known publicEvidence publicExclusion :: "'p \<Rightarrow> bool"
  assumes "known judas"
    "\<not> publicEvidence judas"
    "\<forall> p. publicExclusion p \<longrightarrow> publicEvidence p"
  shows "\<not> (\<forall> p. known p \<longrightarrow> publicEvidence p) \<and> \<not> publicExclusion judas"
  by (rule a_minister_who_knows_a_fault_privately_cannot_infer_that_it_is_established_for_public_discipline[where caseOfFault=judas and privatelyKnown=known and publiclyEstablished=publicEvidence and refusal=publicExclusion, OF assms(1-3)])

lemma denying_sacramental_reception_at_the_dipped_morsel_would_exclude_judass_receiving_only_if_that_were_his_only_possible_occasion:
  fixes morsel :: "'e"
    and receives :: "'e \<Rightarrow> bool"
  assumes "\<not> receives morsel"
    "\<forall> e. receives e \<longrightarrow> e = morsel"
  shows "\<not> (\<exists> e. receives e)"
  using assms by metis

lemma judass_earlier_reception_with_the_disciples_and_the_later_dipped_morsel_are_two_distinct_occasions:
  fixes supper morsel :: "'e"
    and receivesBody dipped :: "'e \<Rightarrow> bool"
  assumes "receivesBody supper"
    "dipped morsel"
    "\<not> receivesBody morsel"
  shows "supper \<noteq> morsel \<and> (\<exists> e. dipped e \<and> \<not> receivesBody e) \<and> \<not> (\<forall> e. dipped e \<longrightarrow> receivesBody e)"
  by (rule the_dipped_morsel_given_to_judas_does_not_supply_the_proposed_sacramental_precedent[where supper=supper and morsel=morsel and judasReceivesBody=receivesBody and servedDipped=dipped, OF assms(1-3)])

lemma chrysostoms_account_of_participation_without_conversion_blocks_a_guarantee_of_conversion_from_outward_participation:
  fixes judas :: "'p"
    and participates converted persists :: "'p \<Rightarrow> bool"
  assumes "participates judas \<and> persists judas"
    "\<forall> p. persists p \<longrightarrow> \<not> converted p"
  shows "(participates judas \<and> \<not> converted judas) \<and> \<not> (\<forall> p. participates p \<longrightarrow> converted p)"
  using assms by blast

lemma judass_concealed_guilt_and_christs_example_of_justice_can_coexist_with_judass_admission_among_the_disciples:
  fixes judas :: "'p"
    and guilty manifest excluded among receives :: "'p \<Rightarrow> bool"
  assumes "guilty judas"
    "\<not> manifest judas"
    "\<forall> p. excluded p \<longrightarrow> manifest p"
    "among judas"
    "\<forall> p. among p \<longrightarrow> \<not> excluded p \<longrightarrow> receives p"
  shows "guilty judas \<and> receives judas \<and> \<not> excluded judas"
proof -
  have ruling: "guilty judas \<and> \<not> excluded judas"
    by (rule concealed_treachery_does_not_supply_the_public_ground_for_excluding_judas[where judas=judas and treachery=guilty and publiclyKnown=manifest and excludedForFault=excluded, OF assms(1-3)])
  from ruling assms(4,5) show ?thesis by blast
qed

end
