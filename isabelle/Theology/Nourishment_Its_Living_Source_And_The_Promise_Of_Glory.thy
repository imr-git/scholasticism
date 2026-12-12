theory Nourishment_Its_Living_Source_And_The_Promise_Of_Glory
  imports Instrumental_Power_The_Truth_Of_The_Utterance_And_Its_Completion
begin

lemma an_argument_excluding_both_initial_grace_and_increase_requires_the_separate_claim_that_all_increase_belongs_to_confirmation:
  fixes firstLife increase confersGrace :: "bool"
  assumes "\<not> firstLife"
    "\<not> increase"
    "confersGrace \<longrightarrow> firstLife \<or> increase"
  shows "\<not> confersGrace"
  using assms by blast

lemma grace_possessed_before_actual_reception_can_have_a_prior_relation_to_the_sacrament_and_still_increase_at_reception:
  fixes before after :: "'t"
    and desire eaten grace increased :: "'t \<Rightarrow> bool"
  assumes "desire before \<and> \<not> eaten before"
    "\<forall> t. desire t \<longrightarrow> grace t"
    "eaten after \<and> grace after"
    "\<forall> t. eaten t \<longrightarrow> grace t \<longrightarrow> increased t"
  shows "(grace before \<and> \<not> eaten before) \<and> increased after \<and> before \<noteq> after"
  using assms by metis

lemma treating_every_spiritual_refreshment_as_exercise_alone_would_exclude_acquisition_of_grace:
  fixes meal :: "'r"
    and refreshes exercises confers :: "'r \<Rightarrow> bool"
  assumes "refreshes meal"
    "\<forall> r. refreshes r \<longrightarrow> exercises r"
    "\<forall> r. exercises r \<longrightarrow> \<not> confers r"
  shows "\<not> confers meal"
  using assms by blast

lemma receiving_charity_as_a_habit_and_being_stirred_to_its_act_can_occur_together:
  fixes reception :: "'r"
    and givesCharity excitesAct refreshes :: "'r \<Rightarrow> bool"
  assumes "givesCharity reception"
    "\<forall> r. givesCharity r \<longrightarrow> excitesAct r"
    "\<forall> r. excitesAct r \<longrightarrow> refreshes r"
  shows "givesCharity reception \<and> excitesAct reception \<and> refreshes reception"
  using assms by blast

lemma allocating_bread_to_body_would_withhold_grace_only_if_the_signs_subject_were_the_only_recipient_of_any_effect:
  fixes bread :: "'s"
    and body soul :: "'p"
    and signifies benefits :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "signifies bread body"
    "body \<noteq> soul"
    "\<forall> s x y. signifies s x \<longrightarrow> benefits s y \<longrightarrow> x = y"
  shows "\<not> benefits bread soul"
  using assms by blast

lemma the_distinct_significations_of_body_and_soul_allow_both_kinds_to_benefit_both_when_each_gives_the_whole_christ:
  fixes bread wine :: "'k"
    and body soul :: "'p"
    and signifies benefits :: "'k \<Rightarrow> 'p \<Rightarrow> bool"
    and whole :: "'k \<Rightarrow> bool"
  assumes "signifies bread body"
    "signifies wine soul"
    "whole bread"
    "whole wine"
    "\<forall> k. whole k \<longrightarrow> benefits k body \<and> benefits k soul"
  shows "(signifies bread body \<and> signifies wine soul) \<and> (benefits bread body \<and> benefits bread soul) \<and> (benefits wine body \<and> benefits wine soul)"
  by (rule the_same_whole_gift_under_bread_and_wine_coexists_with_different_signs_for_the_good_of_body_and_soul[where bread=bread and wine=wine and body=body and soul=soul and signifies=signifies and protects=benefits and receivesWhole=whole, OF assms(1-5)])

lemma the_promise_of_life_in_john_yields_a_grace_conclusion_once_spiritual_life_is_understood_as_life_by_grace:
  fixes flesh :: "'g"
    and givenForLife spiritualLife graceGiving :: "'g \<Rightarrow> bool"
  assumes "givenForLife flesh"
    "\<forall> g. givenForLife g \<longrightarrow> spiritualLife g"
    "\<forall> g. spiritualLife g \<longrightarrow> graceGiving g"
  shows "graceGiving flesh"
  using assms by blast

lemma receiving_the_life_giving_principal_in_the_eucharist_is_distinct_from_receiving_only_an_effect_of_grace:
  fixes increase christ :: "'g"
    and received graceEffect sourceOfGrace :: "'g \<Rightarrow> bool"
  assumes "received increase"
    "graceEffect increase"
    "received christ"
    "sourceOfGrace christ"
    "\<forall> g. sourceOfGrace g \<longrightarrow> \<not> graceEffect g"
  shows "increase \<noteq> christ \<and> (\<exists> g. received g \<and> graceEffect g) \<and> \<not> (\<forall> g. received g \<longrightarrow> graceEffect g)"
  by (rule receiving_the_source_of_grace_as_well_as_its_increase_exceeds_an_effect_only_account[where increase=increase and christ=christ and received=received and aGraceEffect=graceEffect and sourceOfGrace=sourceOfGrace, OF assms(1-5)])

lemma the_wayfarers_present_incapacity_for_full_glory_would_exclude_the_sacrament_as_a_cause_only_if_the_effect_had_to_be_immediate:
  fixes traveler :: "'p"
    and hasViaticum glorified causesFutureGlory :: "'p \<Rightarrow> bool"
  assumes "hasViaticum traveler \<and> \<not> glorified traveler"
    "\<forall> p. causesFutureGlory p \<longrightarrow> glorified p"
  shows "\<not> causesFutureGlory traveler"
  using assms by blast

lemma elijahs_food_precedes_his_arrival_at_horeb_and_can_strengthen_him_for_a_journey_still_to_be_completed:
  fixes meal arrival :: "'t"
    and strengthened atHoreb :: "'t \<Rightarrow> bool"
  assumes "strengthened meal"
    "\<not> atHoreb meal"
    "atHoreb arrival"
  shows "meal \<noteq> arrival \<and> \<not> (\<forall> t. strengthened t \<longrightarrow> atHoreb t)"
  using assms by metis

lemma an_unworthy_recipient_refutes_a_rule_guaranteeing_final_glory_from_actual_reception_alone:
  fixes person :: "'p"
    and receives reachesGlory :: "'p \<Rightarrow> bool"
  assumes "receives person"
    "\<not> reachesGlory person"
  shows "\<not> (\<forall> p. receives p \<longrightarrow> reachesGlory p)"
  using assms by blast

lemma the_reality_of_what_is_received_and_the_loss_of_the_saving_effect_are_compatible_in_augustines_warning:
  fixes body unity :: "'r"
    and signifies contains receives :: "'r \<Rightarrow> bool"
    and savingEffect :: "bool"
  assumes "signifies body"
    "contains body"
    "signifies unity"
    "\<not> contains unity"
    "\<forall> x. contains x \<longrightarrow> receives x"
    "\<not> receives unity"
    "savingEffect \<longrightarrow> receives unity"
  shows "(receives body \<and> body \<noteq> unity \<and> \<not> savingEffect) \<and> \<not> (receives body \<longrightarrow> savingEffect) \<and> \<not> (\<forall> x. signifies x \<longrightarrow> receives x)"
  by (rule failure_of_salutary_effect_in_the_unworthy_recipient_does_not_remove_the_reality_of_the_body_received[where body=body and unity=unity and signifies=signifies and contains=contains and receives=receives and salutaryEffect=savingEffect, OF assms(1-7)])

lemma the_lesser_mode_of_access_under_a_sign_would_exclude_an_effect_of_fuller_vision_only_if_instruments_were_limited_to_their_own_grade:
  fixes sacrament :: "'r"
    and givesFullVision actsAboveOwnGrade :: "'r \<Rightarrow> bool"
  assumes "\<not> actsAboveOwnGrade sacrament"
    "\<forall> r. givesFullVision r \<longrightarrow> actsAboveOwnGrade r"
  shows "\<not> givesFullVision sacrament"
  using assms by blast

lemma receiving_under_a_sign_can_contribute_to_an_end_exceeding_the_signs_own_power_if_it_acts_instrumentally:
  fixes sign principal :: "'a"
    and actsThrough :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and hasPower contributes :: "'a \<Rightarrow> bool"
  assumes "actsThrough sign principal"
    "hasPower principal"
    "\<forall> x y. actsThrough x y \<longrightarrow> hasPower y \<longrightarrow> contributes x"
    "\<not> hasPower sign"
  shows "contributes sign \<and> \<not> (\<forall> a. contributes a \<longrightarrow> hasPower a)"
  by (rule an_instrument_disposing_matter_for_substantial_change_can_share_in_a_principals_power_that_exceeds_its_own[where quality=sign and principal=principal and actsThrough=actsThrough and ableInOwnRight=hasPower and contributes=contributes, OF assms(1-4)])

lemma the_promise_of_eternal_life_in_john_yields_the_glory_conclusion_given_the_articles_identification_of_that_life:
  fixes eatsSpiritually livesForever glorified :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. eatsSpiritually p \<longrightarrow> livesForever p"
    "\<forall> p. livesForever p \<longrightarrow> glorified p"
  shows "\<forall> p. eatsSpiritually p \<longrightarrow> glorified p"
  using assms by blast

lemma the_present_unity_of_the_meal_and_its_perfected_unity_in_glory_can_share_one_object_at_two_distinct_stages:
  fixes journey glory :: "'t"
    and communion :: "'g"
    and participates fully :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "participates journey communion \<and> \<not> fully journey communion"
    "fully glory communion"
  shows "(\<exists> g. participates journey g \<and> fully glory g) \<and> journey \<noteq> glory"
  using assms by metis

end
