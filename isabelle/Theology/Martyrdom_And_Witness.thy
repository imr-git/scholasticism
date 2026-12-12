theory Martyrdom_And_Witness
  imports Courage_And_Reason
begin

lemma steadfast_witness_to_truth_can_be_an_act_of_virtue:
  fixes steadfastForTruth remainsInRationalGood virtuous :: "'a \<Rightarrow> bool"
    and testimony :: "'a"
  assumes "steadfastForTruth testimony"
    "\<forall> a. steadfastForTruth a \<longrightarrow> remainsInRationalGood a"
    "\<forall> a. remainsInRationalGood a \<longrightarrow> virtuous a"
  shows "virtuous testimony"
  using assms by blast

lemma remaining_faithful_under_mortal_persecution_fits_the_proper_matter_of_fortitude:
  fixes keepsFaithOrJustice enduresMortalDanger fortitudeAct :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "keepsFaithOrJustice witness"
    "enduresMortalDanger witness"
    "\<forall> a. keepsFaithOrJustice a \<longrightarrow> enduresMortalDanger a \<longrightarrow> fortitudeAct a"
  shows "fortitudeAct witness"
  using assms by blast

lemma the_value_of_martyrdom_as_a_sign_depends_on_the_charity_it_expresses:
  fixes enduresDeath expressesGreatCharity excellentAsSign :: "'a \<Rightarrow> bool"
    and testimony :: "'a"
  assumes "enduresDeath testimony"
    "expressesGreatCharity testimony"
    "\<forall> a. expressesGreatCharity a \<longrightarrow> excellentAsSign a"
  shows "\<exists> a. enduresDeath a \<and> excellentAsSign a"
  using assms by blast

lemma a_surviving_witness_does_not_meet_the_articles_strict_sense_of_martyrdom:
  fixes completeMartyrdom lifeLost survives :: "'a \<Rightarrow> bool"
    and testimony :: "'a"
  assumes "\<forall> a. completeMartyrdom a \<longrightarrow> lifeLost a"
    "survives testimony"
    "\<forall> a. survives a \<longrightarrow> \<not> lifeLost a"
  shows "\<not> completeMartyrdom testimony"
  using assms by blast

lemma witness_by_a_just_deed_can_express_faith_without_a_verbal_denial_being_demanded:
  fixes standsForJustice expressesFaith explicitCreedalDemand :: "'a \<Rightarrow> bool"
    and testimony :: "'a"
  assumes "standsForJustice testimony"
    "\<forall> a. standsForJustice a \<longrightarrow> expressesFaith a"
    "\<not> explicitCreedalDemand testimony"
  shows "\<exists> a. expressesFaith a \<and> \<not> explicitCreedalDemand a"
  using assms by blast

end
