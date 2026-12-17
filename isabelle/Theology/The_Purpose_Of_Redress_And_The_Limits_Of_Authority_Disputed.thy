theory The_Purpose_Of_Redress_And_The_Limits_Of_Authority_Disputed
  imports The_Culpability_Of_An_Omission_And_The_Mercy_Of_The_Giver_Disputed Redress_And_Intention
begin

lemma the_objection_from_deuteronomy_requires_every_human_claim_of_judgment_to_usurp_a_divine_prerogative:
  fixes claimsJudgment usurps wrongful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. claimsJudgment a \<longrightarrow> usurps a"
    "\<forall> a. usurps a \<longrightarrow> wrongful a"
  shows "\<forall> a. claimsJudgment a \<longrightarrow> wrongful a"
  using assms by blast

lemma the_appeal_to_patience_excludes_every_response_only_under_an_exhaustive_reading_of_toleration:
  fixes response compatibleWithPatience fitting :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. response a \<longrightarrow> \<not> compatibleWithPatience a"
    "\<forall> a. fitting a \<longrightarrow> compatibleWithPatience a"
  shows "\<forall> a. response a \<longrightarrow> \<not> fitting a"
  using assms by blast

lemma calling_the_new_law_a_law_of_love_excludes_every_role_for_fear_only_on_an_exclusive_reading:
  fixes orderedByLove containsServileFear :: "'c \<Rightarrow> bool"
    and community :: "'c"
  assumes "orderedByLove community"
    "\<forall> c. orderedByLove c \<longrightarrow> \<not> containsServileFear c"
  shows "\<not> containsServileFear community"
  using assms by blast

lemma chrysostoms_commendation_of_patience_in_personal_injury_does_not_name_every_ground_of_official_concern:
  fixes onlyPersonal publicConcern :: "'d \<Rightarrow> bool"
    and personalCase publicCase :: "'d"
  assumes "onlyPersonal personalCase"
    "publicConcern publicCase"
    "\<forall> d. onlyPersonal d \<longrightarrow> \<not> publicConcern d"
  shows "personalCase \<noteq> publicCase"
  using assms by blast

lemma the_gloss_on_wheat_and_weeds_is_a_limit_where_innocent_people_would_also_suffer:
  fixes endangersInnocent limitedByParable :: "'c \<Rightarrow> bool"
    and mixedCase :: "'c"
  assumes "endangersInnocent mixedCase"
    "\<forall> c. endangersInnocent c \<longrightarrow> limitedByParable c"
  shows "limitedByParable mixedCase"
  using assms by blast

lemma the_appeal_to_luke_eighteen_treats_the_petition_to_god_as_a_judgment_about_its_good_object:
  fixes hopedFromGod permissibleObject :: "'g \<Rightarrow> bool"
    and justice :: "'g"
  assumes "hopedFromGod justice"
    "\<forall> g. hopedFromGod g \<longrightarrow> permissibleObject g"
  shows "permissibleObject justice"
  using assms by blast

lemma an_official_act_within_a_delegated_charge_differs_in_authority_from_an_independent_claim_to_divine_office:
  fixes withinCharge usurpation :: "'a \<Rightarrow> bool"
    and delegated privateClaim :: "'a"
  assumes "withinCharge delegated"
    "\<not> withinCharge privateClaim"
    "usurpation privateClaim"
  shows "(\<exists> a. withinCharge a) \<and> (\<exists> a. usurpation a \<and> \<not> withinCharge a)"
  using assms by blast

lemma patience_concerning_a_personal_injury_does_not_erase_responsibility_toward_injured_neighbors:
  fixes patientForSelf attendsToNeighbor :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "patientForSelf person"
    "attendsToNeighbor person"
  shows "\<not> (\<forall> p. patientForSelf p \<longrightarrow> \<not> attendsToNeighbor p)"
  using assms by blast

lemma belonging_to_a_community_and_acting_from_love_are_distinct_predicates_in_the_reply:
  fixes member actsFromLove :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "member person"
    "\<not> actsFromLove person"
  shows "\<not> (\<forall> p. member p \<longrightarrow> actsFromLove p)"
  using assms by blast

lemma a_wrong_bearing_on_an_office_and_a_personal_grievance_are_different_grounds_of_description:
  fixes touchesPerson touchesCommunity :: "'a \<Rightarrow> bool"
    and incident :: "'a"
  assumes "touchesPerson incident"
    "touchesCommunity incident"
  shows "\<not> (\<forall> a. touchesPerson a \<longrightarrow> \<not> touchesCommunity a)"
  using assms by blast

lemma wrongdoing_by_some_members_of_a_community_does_not_establish_wrongdoing_by_every_member:
  fixes inCommunity guilty :: "'p \<Rightarrow> bool"
    and innocent offender :: "'p"
  assumes "inCommunity innocent \<and> \<not> guilty innocent"
    "inCommunity offender \<and> guilty offender"
  shows "(\<exists> p. inCommunity p \<and> guilty p) \<and> \<not> (\<forall> p. inCommunity p \<longrightarrow> guilty p)"
  using assms by blast

lemma the_analogy_of_reward_and_redress_depends_on_a_single_description_under_public_exchange:
  fixes publicJustice otherGround :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "publicJustice response"
    "\<forall> a. publicJustice a \<longrightarrow> \<not> otherGround a"
  shows "\<not> otherGround response"
  using assms by blast

lemma the_dispositions_of_courage_and_zeal_exclude_a_distinct_virtue_only_if_disposition_fixes_the_whole_formal_object:
  fixes disposedByCourageOrZeal otherSpecificGround :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "disposedByCourageOrZeal act"
    "otherSpecificGround act"
  shows "\<not> (\<forall> a. disposedByCourageOrZeal a \<longrightarrow> \<not> otherSpecificGround a)"
  using assms by blast

lemma the_objection_from_no_opposed_vice_requires_the_denial_of_both_excess_and_defect:
  fixes specialVirtue hasOpposedVice :: "'v \<Rightarrow> bool"
    and redress :: "'v"
  assumes "\<forall> v. specialVirtue v \<longrightarrow> hasOpposedVice v"
    "\<not> hasOpposedVice redress"
  shows "\<not> specialVirtue redress"
  using assms by blast

lemma ciceros_enumeration_places_redress_among_the_parts_of_justice:
  fixes listedByCicero recognizedPart :: "'v \<Rightarrow> bool"
    and redress :: "'v"
  assumes "listedByCicero redress"
    "\<forall> v. listedByCicero v \<longrightarrow> recognizedPart v"
  shows "recognizedPart redress"
  using assms by blast

lemma the_distinction_between_a_public_debt_and_a_particular_moral_debt_provides_an_analogy_for_redress:
  fixes amount :: "'t \<Rightarrow> 'n"
    and boundByContract :: "'t \<Rightarrow> bool"
    and repayment gift :: "'t"
  assumes "amount repayment = amount gift"
    "boundByContract repayment"
    "\<not> boundByContract gift"
  shows "\<not> (\<forall> a b. amount a = amount b \<longrightarrow> (boundByContract a \<longleftrightarrow> boundByContract b))"
  by (rule equal_returns_can_be_made_under_a_binding_contract_or_spontaneously_as_a_debt_of_gratitude[where repayment=repayment and gift=gift]) (use assms in auto)+

lemma removing_an_impediment_and_supplying_an_acts_remote_motive_do_not_identify_its_specific_object:
  fixes unobstructed rootedInCharity hasSpecificObject :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "unobstructed act"
    "rootedInCharity act"
    "hasSpecificObject act"
  shows "\<exists> a. unobstructed a \<and> rootedInCharity a \<and> hasSpecificObject a"
  using assms by blast

lemma cruelty_and_undue_remissness_are_different_failures_of_the_measure_required_by_justice:
  fixes excessive deficient :: "'a \<Rightarrow> bool"
    and cruelty negligence :: "'a"
  assumes "excessive cruelty \<and> \<not> deficient cruelty"
    "deficient negligence \<and> \<not> excessive negligence"
  shows "cruelty \<noteq> negligence"
  using assms by blast

end
