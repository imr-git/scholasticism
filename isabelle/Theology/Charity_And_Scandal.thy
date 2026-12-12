theory Charity_And_Scandal
  imports Charity_And_Civic_Unity
begin

lemma a_stumbling_block_provides_an_occasion_without_necessitating_a_fall:
  fixes providesOccasion actualFall :: "'a \<Rightarrow> bool"
    and incident :: "'a"
  assumes "providesOccasion incident"
    "\<not> actualFall incident"
  shows "\<not> (\<forall> a. providesOccasion a \<longrightarrow> actualFall a)"
  using assms by blast

lemma a_person_can_take_offense_at_anothers_good_act:
  fixes upright occasionTaken givesCulpableOccasion :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "upright act"
    "occasionTaken act"
    "\<forall> a. upright a \<longrightarrow> \<not> givesCulpableOccasion a"
  shows "occasionTaken act \<and> \<not> givesCulpableOccasion act"
  using assms by blast

lemma the_intended_spiritual_harm_gives_one_form_of_scandal_its_specific_object:
  fixes occasion intendsFall :: "'a \<Rightarrow> bool"
    and deliberate incidental :: "'a"
  assumes "occasion incidental"
    "intendsFall deliberate"
    "\<not> intendsFall incidental"
  shows "deliberate \<noteq> incidental \<and> occasion incidental"
  using assms by metis

lemma a_first_disturbance_can_stop_short_of_completed_consent:
  fixes disturbed consents completeFall :: "'a \<Rightarrow> bool"
    and motion :: "'a"
  assumes "disturbed motion"
    "\<not> consents motion"
    "\<forall> a. completeFall a \<longrightarrow> consents a"
  shows "disturbed motion \<and> \<not> completeFall motion"
  using assms by blast

lemma a_firm_adherence_rules_out_being_moved_away_under_that_description:
  fixes firmlyAdheres turnedAway passivelyScandalized :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "firmlyAdheres person"
    "\<forall> p. firmlyAdheres p \<longrightarrow> \<not> turnedAway p"
    "\<forall> p. passivelyScandalized p \<longrightarrow> turnedAway p"
  shows "\<not> passivelyScandalized person"
  using assms by blast

lemma an_orderly_act_supplies_no_intrinsic_defect_for_active_scandal:
  fixes ordered intrinsicDefect activeScandal :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "ordered act"
    "\<forall> a. ordered a \<longrightarrow> \<not> intrinsicDefect a"
    "\<forall> a. activeScandal a \<longrightarrow> intrinsicDefect a"
  shows "\<not> activeScandal act"
  using assms by blast

lemma a_spiritual_good_required_for_salvation_cannot_be_abandoned_for_any_offense:
  fixes necessary canOmit :: "'g \<Rightarrow> bool"
    and duty :: "'g"
  assumes "necessary duty"
    "\<forall> g. necessary g \<longrightarrow> \<not> canOmit g"
  shows "\<not> (\<forall> g. canOmit g)"
  using assms by blast

lemma custody_for_another_limits_discretion_to_relinquish_temporal_goods:
  fixes heldForOthers entirelyOnesOwn mayFreelySurrender :: "'g \<Rightarrow> bool"
    and deposit :: "'g"
  assumes "heldForOthers deposit"
    "\<forall> g. heldForOthers g \<longrightarrow> \<not> entirelyOnesOwn g"
    "\<forall> g. mayFreelySurrender g \<longrightarrow> entirelyOnesOwn g"
  shows "\<not> mayFreelySurrender deposit"
  using assms by blast

end
