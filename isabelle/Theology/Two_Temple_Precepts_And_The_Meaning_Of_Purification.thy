theory Two_Temple_Precepts_And_The_Meaning_Of_Purification
  imports The_Time_Of_A_Precept_And_The_Senses_Of_A_Saving_Name
begin

lemma a_literal_requirement_of_physical_opening_would_exclude_the_child_from_the_firstborn_rule_on_the_articles_premise_of_virginal_integrity:
  fixes christ :: "'p"
    and presented physicalOpening :: "'p \<Rightarrow> bool"
  assumes "\<not> physicalOpening christ"
    "\<forall> p. presented p \<longrightarrow> physicalOpening p"
  shows "\<not> presented christ"
  using assms by blast

lemma priority_of_this_birth_and_retention_of_virginal_integrity_are_different_claims:
  fixes child :: "'p"
    and noPriorBirth lawCallsFirst preserved :: "'p \<Rightarrow> bool"
  assumes "noPriorBirth child"
    "\<forall> p. noPriorBirth p \<longrightarrow> lawCallsFirst p"
    "preserved child"
  shows "(lawCallsFirst child \<and> preserved child) \<and> \<not> (\<forall> p. lawCallsFirst p \<longrightarrow> \<not> preserved p)"
  using assms by blast

lemma permanent_presence_in_personal_union_would_exclude_presentation_only_if_presenting_required_preceding_absence:
  fixes christ :: "'p"
    and presentAlways presented :: "'p \<Rightarrow> bool"
  assumes "presentAlways christ"
    "\<forall> p. presented p \<longrightarrow> \<not> presentAlways p"
  shows "\<not> presented christ"
  using assms by blast

lemma a_presentation_made_for_the_instruction_of_others_can_be_fitting_without_a_preceding_absence_of_the_one_presented:
  fixes christ :: "'p"
    and presented teachesOthers alwaysPresent :: "'p \<Rightarrow> bool"
  assumes "presented christ"
    "\<forall> p. presented p \<longrightarrow> teachesOthers p"
    "alwaysPresent christ"
  shows "(teachesOthers christ \<and> alwaysPresent christ) \<and> \<not> (\<forall> p. presented p \<longrightarrow> \<not> alwaysPresent p)"
  using assms by blast

lemma a_subordinate_offering_would_be_excluded_only_if_being_the_principal_victim_precluded_every_offering_made_for_that_person:
  fixes christ :: "'p"
    and principal offeredFor :: "'p \<Rightarrow> bool"
  assumes "principal christ"
    "\<forall> p. principal p \<longrightarrow> \<not> offeredFor p"
  shows "\<not> offeredFor christ"
  using assms by blast

lemma observing_the_law_of_the_figure_can_approve_its_divine_origin_without_setting_up_a_second_principal_sacrifice:
  fixes father legislator alien :: "'g"
    and lawOf :: "'g \<Rightarrow> bool"
  assumes "legislator = father"
    "lawOf legislator"
    "father \<noteq> alien"
  shows "lawOf father \<and> legislator \<noteq> alien"
  using assms by auto

lemma preferring_the_lamb_as_an_offering_requires_symbolic_affinity_to_determine_which_sacrifice_the_law_asks_of_a_given_household:
  fixes lamb :: "'g"
    and chiefFigure requiredHere :: "'g \<Rightarrow> bool"
  assumes "chiefFigure lamb"
    "\<forall> g. chiefFigure g \<longrightarrow> requiredHere g"
  shows "requiredHere lamb"
  using assms by blast

lemma the_poor_households_pair_of_birds_is_prescribed_under_a_different_condition_from_the_lamb_and_one_bird:
  fixes family :: "'p"
    and canAffordLamb owesLambAndBird owesPair :: "'p \<Rightarrow> bool"
  assumes "\<not> canAffordLamb family"
    "\<forall> p. \<not> canAffordLamb p \<longrightarrow> owesPair p"
    "\<forall> p. owesLambAndBird p \<longrightarrow> canAffordLamb p"
  shows "(owesPair family \<and> \<not> owesLambAndBird family) \<and> \<not> (\<forall> p. owesPair p \<longrightarrow> owesLambAndBird p)"
  using assms by blast

lemma lukes_testimony_furnishes_an_actual_presentation_at_the_temple:
  fixes child :: "'p"
    and temple :: "'l"
    and presentedAt :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "presentedAt child temple"
  shows "(\<exists> p. presentedAt p temple) \<and> \<not> (\<forall> p. \<not> presentedAt p temple)"
  using assms by blast

lemma the_general_offering_and_the_special_claim_on_the_firstborn_can_coincide_before_any_second_child_has_been_born:
  fixes visit :: "'t"
    and redeemable firstborn second generalOffering firstbornPresentation :: "'t \<Rightarrow> bool"
  assumes "redeemable visit"
    "\<forall> t. redeemable t \<longrightarrow> firstborn t"
    "\<not> second visit"
    "generalOffering visit"
    "\<forall> t. firstborn t \<longrightarrow> firstbornPresentation t"
  shows "(generalOffering visit \<and> firstbornPresentation visit) \<and> \<not> (\<forall> t. firstborn t \<longrightarrow> second t)"
proof -
  have fact: "(firstborn visit \<and> \<not> second visit) \<and> \<not>(\<forall>t. firstborn t \<longrightarrow> second t)" by (rule the_redemption_already_due_for_the_firstborn_cannot_await_the_arrival_of_a_second_child[where redeemable=redeemable and firstborn=firstborn and secondBorn=second and atMonth=visit, OF assms(1-3)])
  from fact assms(4,5) show ?thesis by blast
qed

lemma the_absence_of_impurity_excludes_the_temple_visit_only_if_every_such_visit_is_an_acknowledgment_of_impurity:
  fixes mary :: "'p"
    and attends impure :: "'p \<Rightarrow> bool"
  assumes "\<not> impure mary"
    "\<forall> p. attends p \<longrightarrow> impure p"
  shows "\<not> attends mary"
  using assms by blast

lemma fulfilling_the_prescribed_observance_after_the_days_have_elapsed_is_consistent_with_the_absence_of_personal_need:
  fixes mary :: "'p"
    and daysComplete observes needsCleansing :: "'p \<Rightarrow> bool"
  assumes "daysComplete mary"
    "\<forall> p. daysComplete p \<longrightarrow> observes p"
    "\<not> needsCleansing mary"
  shows "observes mary \<and> \<not> (\<forall> p. observes p \<longrightarrow> needsCleansing p)"
  using assms by blast

lemma the_source_reading_of_the_condition_in_leviticus_can_exclude_legal_obligation_but_not_without_more_a_voluntary_visit:
  fixes mary :: "'p"
    and meetsCondition bound attends :: "'p \<Rightarrow> bool"
  assumes "\<not> meetsCondition mary"
    "\<forall> p. bound p \<longrightarrow> meetsCondition p"
    "\<forall> p. attends p \<longrightarrow> bound p"
  shows "\<not> bound mary \<and> \<not> attends mary"
  using assms by blast

lemma an_observance_freely_performed_by_someone_outside_the_condition_of_the_precept_disproves_the_converse_from_compliance_to_obligation:
  fixes mary :: "'p"
    and qualifying bound observes :: "'p \<Rightarrow> bool"
  assumes "\<not> qualifying mary"
    "\<forall> p. bound p \<longrightarrow> qualifying p"
    "observes mary"
  shows "(observes mary \<and> \<not> bound mary) \<and> \<not> (\<forall> p. observes p \<longrightarrow> bound p)"
proof -
  from assms(1,2) have exempt: "\<not> bound mary" by blast
  have distinction: "\<not>(\<forall>p. observes p \<longrightarrow> bound p)" by (rule observance_as_an_example_does_not_imply_being_bound_by_a_purification_precept[where mary=mary and fulfillsPurificationRule=observes and boundByPurificationRule=bound, OF assms(3) exempt])
  from distinction exempt assms(3) show ?thesis by blast
qed

lemma an_outward_rite_unable_of_itself_to_confer_grace_cannot_explain_an_interior_remission_if_grace_is_required:
  fixes templeRite :: "'r"
    and remitsByOwnPower confersGrace :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. remitsByOwnPower r \<longrightarrow> confersGrace r"
    "\<not> confersGrace templeRite"
  shows "\<not> remitsByOwnPower templeRite"
  using assms by blast

lemma a_cultic_impediment_and_the_guilt_remitted_by_grace_are_two_different_kinds_of_uncleanness:
  fixes rite :: "'r"
    and mary :: "'p"
    and removes admits confers justifies :: "'r \<Rightarrow> bool"
    and irregular guilty :: "'p \<Rightarrow> bool"
  assumes "removes rite"
    "\<forall> r. removes r \<longrightarrow> admits r"
    "\<not> confers rite"
    "\<forall> r. justifies r \<longrightarrow> confers r"
    "\<not> irregular mary \<and> \<not> guilty mary"
  shows "(admits rite \<and> \<not> justifies rite) \<and> \<not> (irregular mary \<or> guilty mary)"
proof -
  have sign: "admits rite \<and> \<not> justifies rite" by (rule ritual_cleansing_and_the_remission_of_guilt_are_distinct[where rite=rite and removesImpediment=removes and admitsToWorship=admits and confersGrace=confers and justifiesByOwnPower=justifies, OF assms(1-4)])
  from sign assms(5) show ?thesis by blast
qed

lemma lukes_purification_occasion_in_aquinass_marian_reading_supports_an_observed_legal_occasion_without_predicating_a_fault:
  fixes mary :: "'p"
    and daysComplete legalOccasion guilty :: "'p \<Rightarrow> bool"
  assumes "daysComplete mary"
    "\<forall> p. daysComplete p \<longrightarrow> legalOccasion p"
  shows "legalOccasion mary \<and> (\<not> guilty mary \<longrightarrow> \<not> (\<forall> p. legalOccasion p \<longrightarrow> guilty p))"
  using assms by blast

end
