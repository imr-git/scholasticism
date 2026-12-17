theory Occasions_Of_Passion_Personal_Choice_And_The_Need_For_Help_Disputed
  imports The_Subject_Of_Choice_And_Two_Causes_Of_Difficulty_Disputed
begin

lemma a_claim_about_a_group_cannot_by_itself_decide_the_firmness_of_each_persons_practical_judgment:
  fixes woman firmJudgment :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "woman witness"
    "firmJudgment witness"
  shows "\<not> (\<forall> p. woman p \<longrightarrow> \<not> firmJudgment p)"
  using assms by blast

lemma a_bodily_condition_that_can_intensify_a_passion_is_not_a_sufficient_cause_of_every_response_to_it:
  fixes strong follows incontinent :: "'a \<Rightarrow> bool"
    and resistance :: "'a"
  assumes "strong resistance"
    "\<not> follows resistance"
    "\<forall> a. incontinent a \<longrightarrow> follows a"
  shows "\<not> (\<forall> a. strong a \<longrightarrow> incontinent a)"
  by (rule bodily_disposition_can_be_an_occasion_without_determining_choice[where strongPassion=strong and followsPassion=follows and incontinent=incontinent and resistance=resistance, OF assms])

lemma the_metaphor_of_victory_does_not_by_itself_identify_the_immediate_subject_of_the_choice:
  fixes moves chooses :: "'f \<Rightarrow> 'a \<Rightarrow> bool"
    and appetite will :: "'f"
    and act :: "'a"
  assumes "moves appetite act"
    "chooses will act"
    "appetite \<noteq> will"
  shows "\<exists> f g. moves f act \<and> chooses g act \<and> f \<noteq> g"
  using assms by blast

lemma aristotles_refusal_to_ascribe_incontinence_to_nonrational_animals_depends_on_requiring_a_judgment_against_which_the_choice_is_made:
  fixes hasAppetite hasRationalJudgment strictlyIncontinent :: "'p \<Rightarrow> bool"
    and animal :: "'p"
  assumes "hasAppetite animal"
    "\<not> hasRationalJudgment animal"
    "\<forall> p. strictlyIncontinent p \<longrightarrow> hasRationalJudgment p"
  shows "hasAppetite animal \<and> \<not> strictlyIncontinent animal"
  using assms by blast

lemma the_strong_woman_invoked_from_proverbs_defeats_the_universal_version_of_the_gendered_generalization:
  fixes woman hasFirmJudgment :: "'p \<Rightarrow> bool"
    and valiant :: "'p"
  assumes "woman valiant"
    "hasFirmJudgment valiant"
  shows "(\<exists> p. woman p \<and> hasFirmJudgment p) \<and> \<not> (\<forall> p. woman p \<longrightarrow> \<not> hasFirmJudgment p)"
  using assms by blast

lemma yielding_before_deliberation_and_abandoning_a_completed_judgment_are_distinct_temporal_patterns:
  fixes deliberatedBefore yielded :: "'a \<Rightarrow> bool"
    and impulsive weak :: "'a"
  assumes "yielded impulsive \<and> \<not> deliberatedBefore impulsive"
    "yielded weak \<and> deliberatedBefore weak"
  shows "yielded impulsive \<and> yielded weak \<and> impulsive \<noteq> weak"
  using assms by metis

lemma yielding_to_an_appetite_is_not_necessitated_by_its_strength_where_resistance_remains_possible:
  fixes strong follows incontinent :: "'a \<Rightarrow> bool"
    and resistance :: "'a"
  assumes "strong resistance"
    "\<not> follows resistance"
    "\<forall> a. incontinent a \<longrightarrow> follows a"
  shows "\<not> (\<forall> a. strong a \<longrightarrow> incontinent a)"
  by (rule bodily_disposition_can_be_an_occasion_without_determining_choice[where strongPassion=strong and followsPassion=follows and incontinent=incontinent and resistance=resistance, OF assms])

lemma the_appeal_to_wisdom_eight_requires_identifying_inability_without_help_with_inability_in_every_circumstance:
  fixes unaided canWithHelp :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> unaided person"
    "canWithHelp person"
  shows "\<not> (\<forall> p. \<not> unaided p \<longrightarrow> \<not> canWithHelp p)"
  using assms by blast

lemma acting_against_a_judgment_is_different_from_never_having_a_judgment_to_follow:
  fixes contraryChoice hasJudgment :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "contraryChoice act"
    "hasJudgment act"
  shows "\<not> (\<forall> a. contraryChoice a \<longrightarrow> \<not> hasJudgment a)"
  using assms by blast

lemma dionysiuss_description_of_pauls_divine_love_uses_a_figurative_sense_of_unrestrained_desire:
  fixes intense fitting strictIncontinence :: "'a \<Rightarrow> bool"
    and paulsLove :: "'a"
  assumes "intense paulsLove"
    "fitting paulsLove"
    "\<forall> a. strictIncontinence a \<longrightarrow> \<not> fitting a"
  shows "\<exists> a. intense a \<and> \<not> strictIncontinence a"
  by (rule a_figurative_use_of_unrestrained_desire_can_indicate_a_good_object[where intenseDesire=intense and fittingObject=fitting and strictIncontinence=strictIncontinence and loveOfGood=paulsLove, OF assms])

lemma pauls_rebuke_in_second_timothy_three_applies_to_the_relevant_moral_sense_of_the_listed_term:
  fixes namedInRebuke fault :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "namedInRebuke conduct"
    "\<forall> a. namedInRebuke a \<longrightarrow> fault a"
  shows "fault conduct"
  using assms by blast

lemma divine_assistance_can_be_needed_for_a_good_act_while_the_assisted_person_performs_it:
  fixes doesParticularGood inNeedOfHealing needsAid :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "doesParticularGood person"
    "inNeedOfHealing person"
    "\<forall> p. inNeedOfHealing p \<longrightarrow> needsAid p"
  shows "doesParticularGood person \<and> needsAid person"
  by (rule a_particular_natural_good_does_not_establish_self_sufficiency[where particularGood=doesParticularGood and wounded=inNeedOfHealing and needsHealing=needsAid and agent=person, OF assms])

lemma a_failure_to_act_on_an_available_judgment_is_compatible_with_a_continuing_capacity_to_resist:
  fixes failsToResist ableToResist :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "failsToResist act"
    "ableToResist act"
  shows "\<not> (\<forall> a. failsToResist a \<longrightarrow> \<not> ableToResist a)"
  using assms by blast

lemma the_analogy_of_overflowing_love_does_not_make_love_of_a_good_object_an_instance_of_the_strict_fault:
  fixes intense fitting strictFault :: "'a \<Rightarrow> bool"
    and love :: "'a"
  assumes "intense love"
    "fitting love"
    "\<forall> a. strictFault a \<longrightarrow> \<not> fitting a"
  shows "\<exists> a. intense a \<and> \<not> strictFault a"
  by (rule a_figurative_use_of_unrestrained_desire_can_indicate_a_good_object[where intenseDesire=intense and fittingObject=fitting and strictIncontinence=strictFault and loveOfGood=love, OF assms])

end
