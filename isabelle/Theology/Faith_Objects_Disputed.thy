theory Faith_Objects_Disputed
  imports Object_Of_Faith
begin

lemma proposed_created_subject_challenges_exclusive_divine_material:
  fixes proposed materialTopic aboutDivinity :: "'c \<Rightarrow> bool"
    and humanity :: "'c"
  assumes "proposed humanity"
    "\<forall> x. proposed x \<longrightarrow> materialTopic x"
    "\<not> aboutDivinity humanity"
  shows "\<not> (\<forall> x. materialTopic x \<longrightarrow> aboutDivinity x)"
  using assms by blast

lemma the_opposed_acts_range_over_scriptural_claims:
  fixes scriptural canBeDenied belongsToFaith divineTopic :: "'c \<Rightarrow> bool"
    and c :: "'c"
  assumes "scriptural c"
    "\<not> divineTopic c"
    "\<forall> p. scriptural p \<longrightarrow> canBeDenied p"
    "\<forall> p. canBeDenied p \<longrightarrow> belongsToFaith p"
  shows "\<exists> p. belongsToFaith p \<and> \<not> divineTopic p"
  using assms by blast

lemma charitys_range_supplies_the_objectors_analogy:
  fixes loved :: "'p \<Rightarrow> bool"
    and neighbor god :: "'p"
  assumes "loved neighbor"
    "neighbor \<noteq> god"
  shows "\<not> (\<forall> x. loved x \<longrightarrow> x = god)"
  using assms by blast

lemma dionysius_identifies_the_truth_in_view:
  fixes simple eternal :: "'g \<Rightarrow> bool"
    and firstTruth ground :: "'g"
  assumes "simple ground \<and> eternal ground"
    "\<forall> g. simple g \<longrightarrow> eternal g \<longrightarrow> g = firstTruth"
  shows "ground = firstTruth"
  using assms by blast

lemma belief_about_a_creature_can_share_the_first_ground:
  fixes believed aboutGod orderedToGod :: "'c \<Rightarrow> bool"
    and ground :: "'c \<Rightarrow> 'g"
    and firstTruth :: "'g"
    and humanity :: "'c"
  assumes "\<forall> p. believed p \<longrightarrow> ground p = firstTruth"
    "\<forall> p. believed p \<longrightarrow> aboutGod p \<or> orderedToGod p"
    "believed humanity"
    "\<not> aboutGod humanity"
  shows "ground humanity = firstTruth \<and> orderedToGod humanity"
  using assms by blast

lemma scriptural_subject_does_not_supply_a_second_formal_ground:
  fixes scriptural :: "'c \<Rightarrow> bool"
    and ground :: "'c \<Rightarrow> 'g"
    and firstTruth :: "'g"
    and createdTopic divineTopic :: "'c"
  assumes "scriptural createdTopic \<and> scriptural divineTopic"
    "\<forall> x. scriptural x \<longrightarrow> ground x = firstTruth"
  shows "ground createdTopic = ground divineTopic"
  using assms by metis

lemma neighbor_can_be_loved_for_god:
  fixes lovedInCharity :: "'p \<Rightarrow> bool"
    and reasonFor :: "'p \<Rightarrow> 'g"
    and divineGood :: "'g"
    and neighbor god :: "'p"
  assumes "lovedInCharity neighbor \<and> lovedInCharity god"
    "\<forall> x. lovedInCharity x \<longrightarrow> reasonFor x = divineGood"
  shows "reasonFor neighbor = reasonFor god"
  using assms by metis

lemma simplicity_of_the_first_truth_yields_the_objectors_conclusion:
  fixes simple complex :: "'o \<Rightarrow> bool"
    and object firstTruth :: "'o"
  assumes "object = firstTruth"
    "simple firstTruth"
    "\<forall> x. simple x \<longrightarrow> \<not> complex x"
  shows "\<not> complex object"
  using assms by metis

lemma creedal_words_point_to_the_thing_confessed:
  fixes names :: "'w \<Rightarrow> 'o \<Rightarrow> bool"
    and terminatesIn :: "'w \<Rightarrow> 'o \<Rightarrow> bool"
    and creed :: "'w"
    and god :: "'o"
  assumes "names creed god"
    "\<forall> w obj. names w obj \<longrightarrow> terminatesIn w obj"
  shows "\<exists> obj. names creed obj \<and> terminatesIn creed obj"
  using assms by blast

lemma inference_from_vision_requires_transferring_its_mode:
  fixes simpleMode :: "'a \<Rightarrow> bool"
    and succeeds :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and sight faith :: "'a"
  assumes "succeeds sight faith"
    "simpleMode sight"
    "\<forall> x y. succeeds x y \<longrightarrow> simpleMode x \<longrightarrow> simpleMode y"
  shows "simpleMode faith"
  using assms by blast

lemma the_intermediate_act_has_propositional_content:
  fixes intermediate judgmentKind propositional :: "'a \<Rightarrow> bool"
    and faith :: "'a"
  assumes "intermediate faith"
    "\<forall> x. intermediate x \<longrightarrow> judgmentKind x"
    "\<forall> x. judgmentKind x \<longrightarrow> propositional x"
  shows "propositional faith"
  using assms by blast

lemma the_first_objection_applies_to_the_thing_believed:
  fixes expresses :: "'c \<Rightarrow> 'o \<Rightarrow> bool"
    and complexExpression :: "'c \<Rightarrow> bool"
    and simpleObject :: "'o \<Rightarrow> bool"
    and c :: "'c"
    and obj :: "'o"
  assumes "complexExpression c"
    "expresses c obj"
    "simpleObject obj"
  shows "\<exists> p. expresses p obj \<and> complexExpression p \<and> simpleObject obj"
  using assms by blast

lemma two_enunciations_can_terminate_in_the_same_thing:
  fixes referent goalOfAssent :: "'c \<Rightarrow> 'o"
    and c d :: "'c"
  assumes "c \<noteq> d"
    "referent c = referent d"
    "\<forall> p. goalOfAssent p = referent p"
  shows "c \<noteq> d \<and> goalOfAssent c = goalOfAssent d"
  using assms by metis

lemma one_referent_can_be_reached_under_two_modes:
  fixes about :: "'a \<Rightarrow> 'o"
    and throughEnunciation :: "'a \<Rightarrow> bool"
    and faith sight :: "'a"
  assumes "about faith = about sight"
    "throughEnunciation faith"
    "\<not> throughEnunciation sight"
  shows "about faith = about sight \<and> faith \<noteq> sight"
  using assms by metis

lemma a_disappointed_expectation_challenges_the_analogy_of_faith:
  fixes expects reachesOutcome :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "expects person"
    "\<not> reachesOutcome person"
  shows "\<not> (\<forall> x. expects x \<longrightarrow> reachesOutcome x)"
  using assms by blast

lemma freedom_of_incarnation_generates_a_modal_objection:
  fixes alternative born testimonyTrue :: "'w \<Rightarrow> bool"
    and w :: "'w"
  assumes "alternative w \<and> \<not> born w"
    "\<forall> v. testimonyTrue v \<longrightarrow> born v"
  shows "\<exists> v. alternative v \<and> \<not> testimonyTrue v"
  using assms by blast

lemma future_tense_after_the_nativity_is_false:
  fixes born alreadyBelievesFuture futureTrue :: "'t \<Rightarrow> bool"
    and later :: "'t"
  assumes "born later"
    "alreadyBelievesFuture later"
    "\<forall> t. born t \<longrightarrow> \<not> futureTrue t"
  shows "alreadyBelievesFuture later \<and> \<not> futureTrue later"
  using assms by blast

lemma an_unconsecrated_instance_challenges_an_unqualified_claim:
  fixes appearance presence :: "'s \<Rightarrow> bool"
    and instanceOfBread :: "'s"
  assumes "appearance instanceOfBread"
    "\<not> presence instanceOfBread"
  shows "\<not> (\<forall> x. appearance x \<longrightarrow> presence x)"
  using assms by blast

lemma truth_as_intellectual_good_excludes_falsehood:
  fixes assentedInFaith perfectIntellect trueOf :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "assentedInFaith p"
    "\<forall> x. assentedInFaith x \<longrightarrow> perfectIntellect x"
    "\<forall> x. perfectIntellect x \<longrightarrow> trueOf x"
  shows "trueOf p"
  using assms by blast

lemma hope_in_help_does_not_assert_unconditional_attainment:
  fixes perseveres attains :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "\<forall> x. perseveres x \<longrightarrow> attains x"
    "\<not> attains person"
  shows "\<not> perseveres person"
  using assms by blast

lemma infallibility_is_relative_to_divine_foreknowledge:
  fixes keepsForeknowledge occurs :: "'w \<Rightarrow> bool"
    and alternative :: "'w"
  assumes "\<not> occurs alternative"
    "\<forall> w. keepsForeknowledge w \<longrightarrow> occurs w"
  shows "\<not> keepsForeknowledge alternative \<and> \<not> (\<forall> w. occurs w)"
  using assms by blast

lemma a_false_date_is_excluded_from_the_ground_of_faith:
  fixes believed trueOf :: "'c \<Rightarrow> bool"
    and ground :: "'c \<Rightarrow> 'g"
    and firstTruth :: "'g"
    and dating :: "'c"
  assumes "\<forall> p. believed p \<longrightarrow> ground p = firstTruth"
    "\<forall> p. ground p = firstTruth \<longrightarrow> trueOf p"
    "\<not> trueOf dating"
  shows "\<not> believed dating"
proof -
  have no_false: "\<forall>p. \<not> trueOf p \<longrightarrow> \<not> believed p"
    by (rule faith_excludes_false[where ground=ground and first_truth=firstTruth]; use assms in auto)
  show ?thesis using no_false assms(3) by blast
qed

lemma the_sacramental_claim_is_conditioned_on_valid_consecration:
  fixes consecrated presence :: "'s \<Rightarrow> bool"
    and instanceOfBread :: "'s"
  assumes "\<forall> x. consecrated x \<longrightarrow> presence x"
    "\<not> presence instanceOfBread"
  shows "\<not> consecrated instanceOfBread \<and> (\<forall> x. consecrated x \<longrightarrow> presence x)"
  using assms by blast

end
