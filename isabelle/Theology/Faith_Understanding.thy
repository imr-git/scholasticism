theory Faith_Understanding
  imports Faith_Effects
begin

lemma a_supernatural_light_is_needed_beyond_the_range_of_natural_insight:
  fixes penetratesBeyondNatural naturalOnly higherLight :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "penetratesBeyondNatural a"
    "\<forall> x. naturalOnly x \<longrightarrow> \<not> penetratesBeyondNatural x"
    "naturalOnly a \<or> higherLight a"
  shows "higherLight a"
  using assms by blast

lemma recognizing_compatibility_can_coexist_with_faith:
  fixes seesNoConflict seesHow believes :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "seesNoConflict p"
    "believes p"
    "\<forall> c. believes c \<longrightarrow> \<not> seesHow c"
  shows "seesNoConflict p \<and> \<not> seesHow p"
  using assms by blast

lemma understanding_has_a_practical_extension_through_eternal_rules:
  fixes governedBy receivesGuidance :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
    and contemplated :: "'r \<Rightarrow> bool"
    and act :: "'a"
    and rule :: "'r"
  assumes "governedBy act rule"
    "contemplated rule"
    "\<forall> a r. governedBy a r \<longrightarrow> contemplated r \<longrightarrow> receivesGuidance a r"
  shows "receivesGuidance act rule"
  using assms by blast

lemma right_supernatural_willing_requires_apprehension_of_its_end:
  fixes grace rightWill graspsEnd :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "grace a"
    "\<forall> x. grace x \<longrightarrow> rightWill x"
    "\<forall> x. rightWill x \<longrightarrow> graspsEnd x"
  shows "graspsEnd a"
  using assms by blast

lemma the_gift_in_its_full_sense_requires_right_judgment_of_the_last_end:
  fixes gift rightEstimate adheres sanctifyingGrace :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "gift a"
    "\<forall> x. gift x \<longrightarrow> rightEstimate x"
    "\<forall> x. rightEstimate x \<longrightarrow> adheres x"
    "\<forall> x. adheres x \<longrightarrow> sanctifyingGrace x"
  shows "sanctifyingGrace a"
  using assms by blast

lemma apprehending_and_judging_distinguish_intellectual_gifts:
  fixes office :: "'g \<Rightarrow> 'o"
    and understanding wisdom :: "'g"
    and penetration judgmentOffice :: "'o"
  assumes "office understanding = penetration"
    "office wisdom = judgmentOffice"
    "penetration \<noteq> judgmentOffice"
  shows "understanding \<noteq> wisdom"
  using assms by metis

lemma intellectual_purity_removes_a_false_corporeal_construal:
  fixes understandsTranscendence imaginesAsBody intellectuallyPure :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "understandsTranscendence a"
    "\<forall> x. understandsTranscendence x \<longrightarrow> \<not> imaginesAsBody x"
    "\<forall> x. understandsTranscendence x \<longrightarrow> intellectuallyPure x"
  shows "intellectuallyPure a \<and> \<not> imaginesAsBody a"
  using assms by blast

lemma the_gift_has_an_intellectual_and_a_voluntary_fruit:
  fixes perfectedInsight delightsInCompletion certain joyful :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "perfectedInsight a \<and> delightsInCompletion a"
    "\<forall> x. perfectedInsight x \<longrightarrow> certain x"
    "\<forall> x. delightsInCompletion x \<longrightarrow> joyful x"
  shows "certain a \<and> joyful a"
  using assms by blast

end
