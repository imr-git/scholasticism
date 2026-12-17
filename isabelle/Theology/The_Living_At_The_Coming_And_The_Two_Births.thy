theory The_Living_At_The_Coming_And_The_Two_Births
  imports Lombard_Resurrection_Memory_And_Suffrages_Arguments The_Child_Of_Classicianus_And_The_Gift_To_Common_Nature
begin

lemma the_continuing_life_of_some_at_the_coming_would_exclude_their_inherited_liability_only_if_every_penalty_were_executed:
  fixes living :: "'p"
    and ordinaryLine dies liable :: "'p \<Rightarrow> bool"
  assumes "ordinaryLine living \<and> \<not> dies living"
    "\<forall> p. liable p \<longrightarrow> dies p"
  shows "(ordinaryLine living \<and> \<not> liable living) \<and> \<not> (\<forall> p. ordinaryLine p \<longrightarrow> liable p)"
  using assms by blast

lemma the_two_readings_of_the_living_at_the_coming_allow_either_a_brief_death_or_a_waived_execution_of_the_ordinary_liability:
  fixes brief immediate :: "'r"
    and immortal dies owesDeath waived :: "'r \<Rightarrow> bool"
  assumes "immortal brief \<and> dies brief"
    "immortal immediate \<and> \<not> dies immediate"
    "owesDeath immediate"
    "\<forall> r. owesDeath r \<longrightarrow> \<not> dies r \<longrightarrow> waived r"
  shows "(immortal brief \<and> immortal immediate) \<and> (owesDeath immediate \<and> waived immediate) \<and> \<not> (\<forall> r. immortal r \<longrightarrow> dies r)"
proof -
 note p = ambroses_momentary_death_and_jeromes_immediate_change_agree_on_immortality_while_disagreeing_about_the_interval[where throughDeath=brief and withoutDeath=immediate and immortal=immortal and diedFirst=dies, OF assms(1,2)]
 from p assms(2-4) show ?thesis by blast
qed

lemma baptismal_remission_would_exclude_transmission_only_if_a_parent_transmitted_the_condition_in_the_same_respect_as_it_was_remitted:
  fixes parent :: "'p"
    and personallyLiable transmits :: "'p \<Rightarrow> bool"
  assumes "\<not> personallyLiable parent"
    "\<forall> p. transmits p \<longrightarrow> personallyLiable p"
  shows "\<not> transmits parent"
  using assms by blast

lemma remission_of_parental_guilt_and_a_remaining_disorder_of_the_generative_nature_have_different_subjects_of_predication:
  fixes parent :: "'p"
    and regenerated liable retainsDisorder generatesInThatRespect :: "'p \<Rightarrow> bool"
  assumes "regenerated parent"
    "\<forall> p. regenerated p \<longrightarrow> \<not> liable p"
    "retainsDisorder parent"
    "\<forall> p. retainsDisorder p \<longrightarrow> generatesInThatRespect p"
  shows "(regenerated parent \<and> \<not> liable parent \<and> generatesInThatRespect parent) \<and> \<not> (\<forall> p. generatesInThatRespect p \<longrightarrow> liable p)"
  using assms by blast

lemma the_greater_value_of_christs_gift_would_restrict_the_scope_of_adams_injury_only_if_greater_value_entailed_coverage_of_every_person_reached_by_the_lesser:
  fixes person :: "'p"
    and receivesGift bearsInjury :: "'p \<Rightarrow> bool"
    and giftGreater :: "bool"
  assumes "giftGreater"
    "\<not> receivesGift person"
    "giftGreater \<longrightarrow> (\<forall> p. bearsInjury p \<longrightarrow> receivesGift p)"
  shows "\<not> bearsInjury person"
  using assms by blast

lemma the_comparison_of_the_two_births_preserves_universality_in_each_domain_while_rebirth_in_christ_has_further_effects:
  fixes reborn :: "'p"
    and adamLine christianBirth inherited receivesGrace actualRemitted orderedToGlory :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. adamLine p \<longrightarrow> inherited p"
    "\<forall> p. christianBirth p \<longrightarrow> receivesGrace p"
    "christianBirth reborn"
    "\<forall> p. receivesGrace p \<longrightarrow> actualRemitted p \<and> orderedToGlory p"
  shows "(\<forall> p. adamLine p \<longrightarrow> inherited p) \<and> (\<forall> p. christianBirth p \<longrightarrow> receivesGrace p) \<and> (actualRemitted reborn \<and> orderedToGlory reborn)"
  using assms by blast

lemma pauls_universal_statement_about_death_in_the_adamic_reading_gives_a_universal_consequence_over_the_corresponding_class:
  fixes relevant deathPassed participated :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. relevant p \<longrightarrow> deathPassed p \<and> participated p"
  shows "(\<forall> p. relevant p \<longrightarrow> deathPassed p) \<and> (\<forall> p. relevant p \<longrightarrow> participated p)"
  using assms by blast

lemma the_domain_of_adamic_generation_explains_the_qualified_universality_of_inheritance_and_the_christological_exception:
  fixes christ :: "'p"
    and generative receivesNature inherits ordinary :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. generative p \<longrightarrow> receivesNature p"
    "\<forall> p. receivesNature p \<longrightarrow> inherits p"
    "\<forall> p. ordinary p \<longrightarrow> generative p"
    "\<not> inherits christ"
  shows "(\<forall> p. ordinary p \<longrightarrow> inherits p) \<and> (\<not> generative christ \<and> \<not> (\<forall> p. inherits p))"
proof -
 note r = transmission_extends_to_the_domain_of_generation[where inGenerativeLine=generative and receivesNature=receivesNature and inheritsDefect=inherits, OF assms(1,2)]
 from r assms(3,4) show ?thesis by blast
qed

end
