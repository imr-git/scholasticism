theory Aquinas_TheOxTheContingentOutcomeAndUniversalCare
  imports Aquinas_OneEndTwoKindsOfEffectAndTheNumerousParticulars
begin

lemma a_swift_racers_failure_to_win_and_a_strong_fighters_failure_to_prevail_refute_sufficiency_without_removing_every_order:
  fixes runner fighter :: "'person"
    and swift wins strong prevails ordered :: "'person \<Rightarrow> bool"
  assumes "swift runner \<and> \<not> wins runner"
    "strong fighter \<and> \<not> prevails fighter"
    "ordered runner \<and> ordered fighter"
  shows "\<not> (\<forall> p. swift p \<longrightarrow> wins p) \<and> \<not> (\<forall> p. strong p \<longrightarrow> prevails p) \<and> (ordered runner \<and> ordered fighter)"
  using assms by blast

lemma pauls_question_about_the_ox_can_exclude_reception_of_a_rational_precept_without_excluding_the_ox_from_governance:
  fixes ox :: "'being"
    and creature governed addressed rational :: "'being \<Rightarrow> bool"
  assumes "creature ox"
    "\<forall> x. creature x \<longrightarrow> governed x"
    "\<not> rational ox"
    "\<forall> x. addressed x \<longrightarrow> rational x"
  shows "(governed ox \<and> \<not> addressed ox) \<and> \<not> (\<forall> x. governed x \<longrightarrow> addressed x)"
  using universal_care_can_include_oxen_without_giving_them_the_rational_law[where ox=ox and creature=creature and governed=governed and lawReceiver=addressed and rational=rational, OF assms] by blast

lemma mastery_of_ones_act_excludes_being_merely_passive_but_does_not_exclude_dependence_in_the_powers_of_self_government:
  fixes human :: "'person"
    and directs ownPowers received autonomous :: "'person \<Rightarrow> bool"
  assumes "directs human \<and> ownPowers human"
    "received human"
    "\<forall> p. autonomous p \<longrightarrow> \<not> received p"
  shows "(directs human \<and> \<not> autonomous human) \<and> \<not> (\<forall> p. directs p \<longrightarrow> autonomous p)"
  using assms by blast

lemma augustines_examples_of_a_feather_and_a_leaf_broaden_the_range_of_the_premise_before_his_inference_about_earthly_kingdoms:
  fixes feather leaf kingdom :: "'thing"
    and created hasOrderedParts governed :: "'thing \<Rightarrow> bool"
  assumes "hasOrderedParts feather \<and> hasOrderedParts leaf"
    "created kingdom"
    "\<forall> x. hasOrderedParts x \<longrightarrow> governed x"
    "\<forall> p. created p \<longrightarrow> governed p"
  shows "(governed feather \<and> governed leaf) \<and> governed kingdom \<and> \<not> (\<exists> p. created p \<and> \<not> governed p)"
  using assms by blast

lemma universal_production_and_universal_orientation_to_the_good_each_exclude_an_unprovided_creature_under_their_respective_governance_principles:
  fixes created produced perfected directed governed :: "'thing \<Rightarrow> bool"
  assumes "\<forall> x. created x \<longrightarrow> produced x"
    "\<forall> x. produced x \<longrightarrow> perfected x"
    "\<forall> x. perfected x \<longrightarrow> governed x"
    "\<forall> x. created x \<longrightarrow> directed x"
    "\<forall> x. directed x \<longrightarrow> governed x"
  shows "(\<forall> x. created x \<longrightarrow> perfected x \<and> governed x) \<and> \<not> (\<exists> x. created x \<and> \<not> governed x)"
  using every_created_being_falls_within_the_order_to_the_divine_good[where created=created and orderedToGood=directed and governed=governed, OF assms(4,5)] assms(1,2,3) by blast

lemma the_vision_in_ezekiel_reports_the_peoples_denial_of_divine_care_while_the_speaking_judge_counts_their_acts:
  fixes people judge :: "'person"
    and abandonment verdict :: "'claim"
    and endorses narrates :: "'person \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes "endorses people abandonment"
    "narrates judge abandonment"
    "endorses judge verdict"
    "\<forall> s. endorses s verdict \<longrightarrow> \<not> endorses s abandonment"
  shows "(narrates judge abandonment \<and> \<not> endorses judge abandonment) \<and> people \<noteq> judge"
  using assms by auto

lemma a_chance_outcome_possible_for_each_kind_of_generable_thing_need_not_make_every_outcome_in_each_kind_chance:
  fixes kind :: "'kind"
    and usual :: "'event"
    and occurs chance :: "'kind \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "\<forall> k. \<exists> e. occurs k e \<and> chance k e"
    "occurs kind usual \<and> \<not> chance kind usual"
  shows "(\<exists> e. occurs kind e \<and> chance kind e) \<and> \<not> (\<forall> k e. occurs k e \<longrightarrow> chance k e)"
  using assms by blast

lemma the_ox_can_be_provided_for_through_a_law_addressed_to_its_rational_keeper:
  fixes keeper ox :: "'being"
    and creature governed addressed rational :: "'being \<Rightarrow> bool"
    and entrusted benefits owes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "creature ox"
    "\<forall> p. creature p \<longrightarrow> governed p"
    "\<not> rational ox"
    "\<forall> p. addressed p \<longrightarrow> rational p"
    "entrusted keeper ox"
    "benefits keeper ox"
    "\<forall> p q. entrusted p q \<longrightarrow> benefits p q \<longrightarrow> owes p q"
    "addressed keeper"
  shows "(governed ox \<and> owes keeper ox) \<and> (addressed keeper \<and> \<not> addressed ox) \<and> keeper \<noteq> ox"
  using delegating_the_care_of_the_ox_to_a_rational_keeper_leaves_the_ox_within_divine_providence[where keeper=keeper and ox=ox and creature=creature and governed=governed and lawReceiver=addressed and rational=rational and assigned=entrusted and receivesBenefit=benefits and owesProvision=owes, OF assms] by blast

lemma divine_governance_of_the_powers_of_intellect_and_will_is_compatible_with_an_act_held_to_be_ones_own:
  fixes intellect will :: "'power"
    and deed :: "'act"
    and directsItself :: "'act \<Rightarrow> bool"
    and uses :: "'act \<Rightarrow> 'power \<Rightarrow> bool"
    and needsDirection :: "'power \<Rightarrow> bool"
  assumes "directsItself deed"
    "uses deed intellect \<and> uses deed will"
    "\<forall> p. uses deed p \<longrightarrow> needsDirection p"
  shows "(directsItself deed \<and> needsDirection intellect \<and> needsDirection will) \<and> \<not> (\<forall> p. uses deed p \<longrightarrow> \<not> needsDirection p)"
  using assms by blast

end
