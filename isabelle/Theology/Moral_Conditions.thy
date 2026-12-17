theory Moral_Conditions
  imports Moral_Attainment
begin

lemma delight_accompanies_happiness:
  fixes happy possesses rests delights :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> x. happy x \<longrightarrow> possesses x"
    "\<forall> x. possesses x \<longrightarrow> rests x"
    "\<forall> x. rests x \<longrightarrow> delights x"
    "happy p"
  shows "delights p"
  using assms by blast

lemma vision_explains_repose:
  fixes explains :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and vision delight :: "'g"
  assumes "explains vision delight"
    "\<forall> x y. explains x y \<longrightarrow> \<not> explains y x"
  shows "\<not> explains delight vision \<and> vision \<noteq> delight"
  using assms by blast

lemma vision_comprehension_fruition:
  fixes happy perfectKnowledge present loved vision comprehension fruition :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> x. happy x \<longrightarrow> perfectKnowledge x \<and> present x \<and> loved x"
    "\<forall> x. perfectKnowledge x \<longrightarrow> vision x"
    "\<forall> x. present x \<longrightarrow> comprehension x"
    "\<forall> x. present x \<longrightarrow> loved x \<longrightarrow> fruition x"
    "happy p"
  shows "vision p \<and> comprehension p \<and> fruition p"
  using assms by blast

lemma vision_orders_the_will:
  fixes happy seesGoodness upright :: "'p \<Rightarrow> bool"
    and loves ordered :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> x. happy x \<longrightarrow> seesGoodness x"
    "\<forall> x g. seesGoodness x \<longrightarrow> loves x g \<longrightarrow> ordered x g"
    "\<forall> x. (\<forall> g. loves x g \<longrightarrow> ordered x g) \<longrightarrow> upright x"
    "happy p"
  shows "upright p"
  using assms by blast

lemma separated_saints_have_vision:
  fixes separatedSaint present faithWithoutSight sees :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> x. separatedSaint x \<longrightarrow> present x"
    "\<forall> x. faithWithoutSight x \<longrightarrow> \<not> present x"
    "\<forall> x. faithWithoutSight x \<or> sees x"
    "separatedSaint p"
  shows "sees p"
  using assms by blast

lemma perfection_does_not_require_disembodiment:
  fixes natural excludes :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and perfected mustFleeBody :: "'p \<Rightarrow> bool"
    and p :: "'p"
    and bodilyUnion :: "'g"
  assumes "natural p bodilyUnion"
    "\<forall> x y. perfected x \<longrightarrow> natural x y \<longrightarrow> \<not> excludes x y"
    "\<forall> x. mustFleeBody x \<longrightarrow> excludes x bodilyUnion"
    "perfected p"
  shows "\<not> mustFleeBody p"
  using assms by blast

lemma animal_instruments_and_final_vision:
  fixes blessed separated spiritual animalLife :: "'p \<Rightarrow> bool"
    and needs :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and external :: "'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "\<forall> x. blessed x \<longrightarrow> separated x \<or> spiritual x"
    "\<forall> x. separated x \<longrightarrow> \<not> animalLife x"
    "\<forall> x. spiritual x \<longrightarrow> \<not> animalLife x"
    "\<forall> x y. external y \<longrightarrow> needs x y \<longrightarrow> animalLife x"
    "blessed p"
    "external g"
  shows "\<not> needs p g"
  using assms by blast

lemma fullness_suffices_without_companions:
  fixes happy full lacksGood dependsOnFriends :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> x. happy x \<longrightarrow> full x"
    "\<forall> x. full x \<longrightarrow> \<not> lacksGood x"
    "\<forall> x. dependsOnFriends x \<longrightarrow> lacksGood x"
    "happy p"
  shows "\<not> dependsOnFriends p"
  using assms by blast

end
