theory Aquinas_TheCommonSourceOfLightAndTheChoiceOfAListener
  imports Aquinas_ThePlaceOfAnActAndTheReachOfItsMeaning
begin

lemma equal_distance_for_two_listeners_cannot_explain_their_difference_in_hearing_but_does_not_exclude_a_selection_of_one:
  fixes chosen other :: "'hearer"
    and distance :: "'hearer \<Rightarrow> nat"
    and hears :: "'hearer \<Rightarrow> bool"
  assumes "distance chosen = distance other"
    "hears chosen \<and> \<not> hears other"
  shows "(\<exists> a b. distance a = distance b \<and> hears a \<and> \<not> hears b) \<and> \<not> (\<forall> a b. distance a = distance b \<longrightarrow> (hears a \<longleftrightarrow> hears b))"
  using assms by blast

lemma sharing_the_power_to_understand_does_not_supply_the_same_intentionally_addressed_object_to_every_intellect:
  fixes one other :: "'angel"
    and capable addressed understands :: "'angel \<Rightarrow> bool"
  assumes "capable one \<and> capable other"
    "addressed one \<and> \<not> addressed other"
    "\<forall> a. understands a \<longleftrightarrow> capable a \<and> addressed a"
  shows "(understands one \<and> \<not> understands other) \<and> \<not> (\<forall> a. capable a \<longrightarrow> understands a)"
  using assms by blast

lemma a_rule_of_common_transmission_for_illuminations_does_not_extend_to_every_member_of_the_wider_class_of_speech:
  fixes lesson request :: "'act"
    and illumination speech common :: "'act \<Rightarrow> bool"
  assumes "illumination lesson"
    "\<forall> a. illumination a \<longrightarrow> speech a"
    "\<forall> a. illumination a \<longrightarrow> common a"
    "speech request \<and> \<not> common request"
  shows "(\<exists> a. speech a \<and> common a) \<and> \<not> illumination request \<and> \<not> (\<forall> a. speech a \<longrightarrow> common a)"
  using assms by blast

lemma the_human_example_of_one_addressee_and_the_angelic_conclusion_depend_on_the_power_to_select_a_recipient:
  fixes human angelic :: "'act \<Rightarrow> bool"
    and intendedOnly :: "'act \<Rightarrow> bool"
  assumes "\<exists> a. human a \<and> intendedOnly a"
    "\<forall> a. human a \<longrightarrow> intendedOnly a \<longrightarrow> (\<exists> b. angelic b \<and> intendedOnly b)"
  shows "(\<exists> b. angelic b \<and> intendedOnly b) \<and> \<not> (\<forall> b. angelic b \<longrightarrow> \<not> intendedOnly b)"
  using assms by blast

lemma the_speakers_choice_of_an_addressee_preserves_private_speech_even_if_all_possible_hearers_are_equally_near:
  fixes pupil bystander :: "'angel"
    and addressed hears :: "'angel \<Rightarrow> bool"
    and distance :: "'angel \<Rightarrow> nat"
  assumes "addressed pupil"
    "\<not> addressed bystander"
    "\<forall> a. hears a \<longleftrightarrow> addressed a"
    "distance pupil = distance bystander"
  shows "(hears pupil \<and> \<not> hears bystander) \<and> \<not> (\<forall> a b. distance a = distance b \<longrightarrow> (hears a \<longleftrightarrow> hears b))"
  using voluntary_address_can_be_selective_among_angelic_hearers[where intended=pupil and bystander=bystander and addressed=addressed and hears=hears, OF assms(1-3)] assms(4) by blast

lemma the_two_unaddressed_listener_arguments_can_fail_together_when_the_bystander_has_both_adequate_power_and_equal_proximity:
  fixes listener stranger :: "'hearer"
    and distance :: "'hearer \<Rightarrow> nat"
    and capable hears :: "'hearer \<Rightarrow> bool"
  assumes "hears listener"
    "\<not> hears stranger"
    "capable stranger"
    "distance listener = distance stranger"
  shows "\<not> (\<forall> a. capable a \<longrightarrow> hears a) \<and> \<not> (\<forall> a b. distance a = distance b \<longrightarrow> hears a \<longrightarrow> hears b)"
  using assms by blast

lemma a_shared_first_rule_and_an_individually_owned_will_give_different_reasons_for_the_scope_of_an_address:
  fixes listener stranger :: "'angel"
    and doctrine purpose :: "'content"
    and receives :: "'angel \<Rightarrow> 'content \<Rightarrow> bool"
    and intended :: "'angel \<Rightarrow> bool"
  assumes "\<forall> a. receives a doctrine"
    "intended listener \<and> \<not> intended stranger"
    "\<forall> a. receives a purpose \<longleftrightarrow> intended a"
  shows "(receives listener doctrine \<and> receives stranger doctrine) \<and> (receives listener purpose \<and> \<not> receives stranger purpose) \<and> doctrine \<noteq> purpose"
  using assms by metis

end
