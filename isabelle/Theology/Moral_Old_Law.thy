theory Moral_Old_Law
  imports Moral_Change_Of_Law
begin

lemma the_old_law_can_be_good_and_incomplete:
  fixes consonant good confersGrace perfect :: "'l \<Rightarrow> bool"
    and oldLaw :: "'l"
  assumes "consonant oldLaw"
    "\<forall> x. consonant x \<longrightarrow> good x"
    "\<not> confersGrace oldLaw"
    "\<forall> x. perfect x \<longrightarrow> confersGrace x"
  shows "good oldLaw \<and> \<not> perfect oldLaw"
  using assms by blast

lemma preparation_and_fulfillment_belong_to_one_saving_order:
  fixes governor :: "'w \<Rightarrow> 'g"
    and principalOfEnd :: "'e \<Rightarrow> 'g"
    and endOf :: "'w \<Rightarrow> 'e"
    and law grace :: "'w"
  assumes "endOf law = endOf grace"
    "\<forall> x. governor x = principalOfEnd (endOf x)"
  shows "governor law = governor grace"
  using assms by metis

lemma a_minister_can_deliver_what_derives_from_a_principal_giver:
  fixes serves :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and delivers authors :: "'a \<Rightarrow> 'l \<Rightarrow> bool"
    and god angel :: "'a"
    and l :: "'l"
  assumes "serves angel god"
    "delivers angel l"
    "\<forall> a p x. serves a p \<longrightarrow> delivers a x \<longrightarrow> authors p x"
  shows "delivers angel l \<and> authors god l"
  using assms by blast

lemma the_historical_choice_of_a_people_follows_the_prior_promise:
  fixes inheritsPromise setApart receivesLaw :: "'p \<Rightarrow> bool"
    and people :: "'p"
  assumes "inheritsPromise people"
    "\<forall> x. inheritsPromise x \<longrightarrow> setApart x"
    "\<forall> x. setApart x \<longrightarrow> receivesLaw x"
  shows "receivesLaw people"
  using assms by blast

lemma the_natural_and_positive_precepts_have_different_domains:
  fixes inCommunity naturalDuty specialDuty :: "'p \<Rightarrow> bool"
    and outsider :: "'p"
  assumes "\<forall> x. naturalDuty x"
    "\<forall> x. specialDuty x \<longrightarrow> inCommunity x"
    "\<not> inCommunity outsider"
  shows "naturalDuty outsider \<and> \<not> specialDuty outsider"
  using assms by blast

lemma the_written_law_can_intervene_between_nature_and_grace:
  fixes obscuresNaturalRule needsAid preparesForGrace fitsWrittenLaw :: "'s \<Rightarrow> bool"
    and age :: "'s"
  assumes "obscuresNaturalRule age"
    "preparesForGrace age"
    "\<forall> x. obscuresNaturalRule x \<longrightarrow> needsAid x"
    "\<forall> x. needsAid x \<longrightarrow> preparesForGrace x \<longrightarrow> fitsWrittenLaw x"
  shows "fitsWrittenLaw age"
  using assms by blast

end
