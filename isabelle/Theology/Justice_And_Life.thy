theory Justice_And_Life
  imports Justice_And_Partiality
begin

lemma the_genesis_food_grants_include_two_different_scriptural_examples:
  fixes grantedForFood :: "'k \<Rightarrow> bool"
    and plants animals :: "'k"
  assumes "grantedForFood plants"
    "grantedForFood animals"
    "plants \<noteq> animals"
  shows "\<exists> x y. grantedForFood x \<and> grantedForFood y \<and> x \<noteq> y"
  using assms by blast

lemma a_part_whole_analogy_needs_a_further_premise_about_the_good_of_the_community:
  fixes concernsMember harmsCommonGood preservesCommonGood fitsAnalogy :: "'c \<Rightarrow> bool"
    and countercase :: "'c"
  assumes "concernsMember countercase"
    "harmsCommonGood countercase"
    "\<forall> c. harmsCommonGood c \<longrightarrow> \<not> preservesCommonGood c"
    "\<forall> c. fitsAnalogy c \<longrightarrow> preservesCommonGood c"
  shows "concernsMember countercase \<and> \<not> fitsAnalogy countercase"
  using assms by blast

lemma care_for_a_community_does_not_belong_to_every_private_person_as_an_office:
  fixes holdsPublicTrust entitledByOffice :: "'p \<Rightarrow> bool"
    and privatePerson :: "'p"
  assumes "\<not> holdsPublicTrust privatePerson"
    "\<forall> p. entitledByOffice p \<longrightarrow> holdsPublicTrust p"
  shows "\<not> entitledByOffice privatePerson"
  using assms by blast

lemma imitation_of_christs_nonretaliation_shapes_the_ministry_of_the_altar:
  fixes ministersAtAltar representsPassion calledToNonretaliation :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "ministersAtAltar minister"
    "\<forall> p. ministersAtAltar p \<longrightarrow> representsPassion p"
    "\<forall> p. representsPassion p \<longrightarrow> calledToNonretaliation p"
  shows "calledToNonretaliation minister"
  using assms by blast

lemma the_preservation_of_one_members_life_is_also_a_good_of_the_community:
  fixes memberOf lifeContributesTo :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and person :: "'p"
    and community :: "'c"
  assumes "memberOf person community"
    "\<forall> p c. memberOf p c \<longrightarrow> lifeContributesTo p c"
  shows "\<exists> c. memberOf person c \<and> lifeContributesTo person c"
  using assms by blast

lemma innocence_excludes_the_claim_of_personal_culpability:
  fixes innocent guilty treatedAsCulpableWithJustice :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "innocent person"
    "\<forall> p. innocent p \<longrightarrow> \<not> guilty p"
    "\<forall> p. treatedAsCulpableWithJustice p \<longrightarrow> guilty p"
  shows "\<not> treatedAsCulpableWithJustice person"
  using assms by blast

lemma two_effects_of_one_act_need_not_share_the_same_intention:
  fixes causes intends :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and intended incidental :: "'e"
  assumes "causes act intended"
    "causes act incidental"
    "intends act intended"
    "\<not> intends act incidental"
  shows "(\<exists> e. causes act e \<and> intends act e) \<and> (\<exists> e. causes act e \<and> \<not> intends act e)"
  using assms by blast

lemma an_unforeseen_outcome_does_not_settle_the_question_of_due_care:
  fixes unintended dueCare culpablyNegligent :: "'a \<Rightarrow> bool"
    and event :: "'a"
  assumes "unintended event"
    "dueCare event"
    "\<forall> a. culpablyNegligent a \<longrightarrow> \<not> dueCare a"
  shows "unintended event \<and> \<not> culpablyNegligent event"
  using assms by blast

end
