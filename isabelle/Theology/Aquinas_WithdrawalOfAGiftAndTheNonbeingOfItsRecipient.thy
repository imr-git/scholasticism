theory Aquinas_WithdrawalOfAGiftAndTheNonbeingOfItsRecipient
  imports Aquinas_SaltTheFirstMotionAndTheCausesOfPersistence
begin

lemma augustines_exclusion_of_god_as_positive_cause_of_defection_requires_a_further_identification_to_exclude_withdrawal:
  fixes stops decaysFromPositiveAct :: "'case \<Rightarrow> bool"
  assumes "\<forall> s. \<not> decaysFromPositiveAct s"
    "\<forall> s. stops s \<longrightarrow> decaysFromPositiveAct s"
  shows "\<not> (\<exists> s. stops s)"
  using assms by blast

lemma gods_unfailing_goodness_does_not_by_itself_make_each_creatures_existence_a_necessary_consequence:
  fixes given withheld :: "'order"
    and godGood creatureExists :: "'order \<Rightarrow> bool"
  assumes "\<forall> sc. godGood sc"
    "creatureExists given"
    "\<not> creatureExists withheld"
  shows "(godGood given \<and> creatureExists given) \<and> (godGood withheld \<and> \<not> creatureExists withheld) \<and> \<not> (\<forall> sc. godGood sc \<longrightarrow> creatureExists sc)"
  using assms by blast

lemma corruption_with_a_positive_generated_term_does_not_exhibit_a_change_whose_product_is_nothing:
  fixes corruption :: "'act"
    and newForm :: "'effect"
    and produced :: "'act \<Rightarrow> 'effect \<Rightarrow> bool"
    and acting :: "'act \<Rightarrow> bool"
  assumes "acting corruption \<and> produced corruption newForm"
    "\<forall> a. acting a \<longrightarrow> (\<exists> e. produced a e)"
  shows "(\<exists> e. produced corruption e) \<and> \<not> (\<exists> a. acting a \<and> \<not> (\<exists> e. produced a e))"
  using assms by blast

lemma a_prayer_against_being_reduced_to_nothing_and_a_prayer_against_being_made_few_differ_in_what_the_words_alone_support:
  fixes before after :: "nat"
  assumes "0 < after"
    "after < before"
  shows "(after < before \<and> after \<noteq> 0) \<and> \<not> (\<forall> n. n < before \<longrightarrow> n = 0)"
  using assms by auto

lemma jeromes_reading_of_the_petition_as_paternal_correction_retains_a_subject_capable_of_amendment:
  fixes petitioner :: "'being"
    and chastened stillExists amended :: "'being \<Rightarrow> bool"
  assumes "chastened petitioner"
    "\<forall> x. chastened x \<longrightarrow> amended x"
    "\<forall> x. amended x \<longrightarrow> stillExists x"
  shows "(amended petitioner \<and> stillExists petitioner) \<and> \<not> (\<forall> x. chastened x \<longrightarrow> \<not> stillExists x)"
  using assms by blast

lemma a_naturally_invariant_production_and_a_freely_selected_created_effect_give_different_answers_to_the_power_to_withhold:
  fixes divine created :: "'good"
    and willed necessary freeChoice :: "'good \<Rightarrow> bool"
  assumes "necessary divine"
    "\<forall> x. x \<noteq> divine \<longrightarrow> willed x \<longrightarrow> \<not> necessary x"
    "\<forall> x. willed x \<longrightarrow> \<not> necessary x \<longrightarrow> freeChoice x"
    "willed created \<and> created \<noteq> divine"
  shows "(necessary divine \<and> freeChoice created) \<and> \<not> necessary created"
  using the_divine_goodness_is_necessary_as_an_end_while_an_act_concerning_a_created_good_can_be_free[where god=divine and work=created and willed=willed and necessary=necessary and freeChoice=freeChoice, OF assms] assms by blast

lemma the_power_to_withhold_continued_being_and_the_dependence_of_an_existing_creature_jointly_support_the_conditional_of_annihilation:
  fixes creature :: "'thing"
    and existsNow sustained canWithdraw :: "'thing \<Rightarrow> bool"
  assumes "existsNow creature"
    "\<forall> x. existsNow x \<longrightarrow> sustained x"
    "canWithdraw creature"
  shows "(canWithdraw creature \<and> (\<not> sustained creature \<longrightarrow> \<not> existsNow creature)) \<and> (existsNow creature \<and> sustained creature)"
  using withdrawal_of_the_gift_of_being_would_leave_no_subsisting_effect[where creature=creature and existsNow=existsNow and sustained=sustained and canWithdraw=canWithdraw, OF assms(2,3)] assms by blast

lemma the_absence_of_a_required_giving_act_suffices_for_the_effects_absence_without_producing_nonbeing_as_a_positive_term:
  fixes withheld :: "'case"
    and existsAt activity producedNothing :: "'case \<Rightarrow> bool"
  assumes "\<forall> c. existsAt c \<longrightarrow> activity c"
    "\<not> activity withheld"
    "\<forall> c. producedNothing c \<longrightarrow> activity c"
  shows "\<not> existsAt withheld \<and> \<not> producedNothing withheld"
  using assms by blast

lemma created_goods_can_depend_on_divine_goodness_while_divine_goodness_has_no_reciprocal_dependence_on_their_existence:
  fixes made withheld :: "'order"
    and goodness :: "'order \<Rightarrow> nat"
    and creatureExists :: "'order \<Rightarrow> bool"
  assumes "goodness made = goodness withheld"
    "creatureExists made"
    "\<not> creatureExists withheld"
  shows "(goodness made = goodness withheld \<and> made \<noteq> withheld) \<and> \<not> (\<forall> a b. goodness a = goodness b \<longrightarrow> (creatureExists a \<longleftrightarrow> creatureExists b))"
  using assms by metis

lemma cessation_of_the_required_activity_differs_from_an_action_having_nothing_as_its_generated_effect:
  fixes withdrawn :: "'case"
    and existsAt sustaining active :: "'case \<Rightarrow> bool"
    and product :: "'case \<Rightarrow> 'term \<Rightarrow> bool"
  assumes "\<forall> c. existsAt c \<longrightarrow> sustaining c"
    "\<not> sustaining withdrawn"
    "\<forall> c. active c \<longrightarrow> (\<exists> t. product c t)"
  shows "\<not> existsAt withdrawn \<and> \<not> (\<exists> c. active c \<and> \<not> (\<exists> t. product c t))"
  using assms by blast

end
