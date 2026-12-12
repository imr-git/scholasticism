theory Aquinas_AngelicEnd
  imports Aquinas_AngelicLove
begin

lemma initial_natural_perfection_and_later_glory:
  fixes angel :: "'e"
    and naturallyComplete alreadySees acquiredByNature :: "'e \<Rightarrow> bool"
  assumes "naturallyComplete angel"
      "(\<forall> x. alreadySees x \<longrightarrow> acquiredByNature x)"
      "\<not> acquiredByNature angel"
  shows "naturallyComplete angel \<and> \<not> alreadySees angel"
  using assms by blast

lemma conversion_to_glory_requires_grace:
  fixes angel :: "'e"
    and turnsToGlory naturallySufficient helpedByGrace :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. turnsToGlory x \<longrightarrow> naturallySufficient x \<or> helpedByGrace x)"
      "\<not> naturallySufficient angel"
  shows "turnsToGlory angel \<longrightarrow> helpedByGrace angel"
  using assms by blast

lemma grace_at_creation_on_the_analogy_of_a_seed:
  fixes angel :: "'e"
    and glory grace :: "'f"
    and seedOf :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and intended :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and initiallyGiven :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "intended angel glory"
      "seedOf grace glory"
      "(\<forall> a f g. intended a g \<longrightarrow> seedOf f g \<longrightarrow> initiallyGiven a f)"
  shows "initiallyGiven angel grace"
  using assms by blast

lemma merit_requires_grace_before_fruition:
  fixes meriting enjoying initialGrace perfectedGrace :: "'t \<Rightarrow> bool"
  assumes "(\<forall> t. meriting t \<longrightarrow> initialGrace t)"
      "(\<forall> t. enjoying t \<longrightarrow> perfectedGrace t)"
      "(\<forall> t. initialGrace t \<longrightarrow> \<not> perfectedGrace t)"
  shows "(\<forall> t. meriting t \<longrightarrow> initialGrace t \<and> \<not> enjoying t)"
  using assms by blast

lemma one_act_of_charity_and_immediate_fruition:
  fixes angel :: "'e"
    and firstAct :: "'t"
    and charitable meritorious :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and fruitionAfter :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "charitable angel firstAct"
      "(\<forall> x t. charitable x t \<longrightarrow> meritorious x t)"
      "(\<forall> t. meritorious angel t \<longrightarrow> fruitionAfter angel t)"
  shows "meritorious angel firstAct \<and> fruitionAfter angel firstAct"
  using assms by blast

lemma different_capacities_and_degrees_of_glory:
  fixes moreGifted strongerConversion moreGrace moreGlory :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> a b. moreGifted a b \<longrightarrow> strongerConversion a b)"
      "(\<forall> a b. strongerConversion a b \<longrightarrow> moreGrace a b)"
      "(\<forall> a b. strongerConversion a b \<longrightarrow> moreGlory a b)"
  shows "(\<forall> a b. moreGifted a b \<longrightarrow> moreGrace a b \<and> moreGlory a b)"
  using assms by blast

lemma natural_acts_preserved_in_beatitude:
  fixes angel :: "'e"
    and knowing loving :: "'f"
    and naturalAct preservedInGlory :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "naturalAct angel knowing \<and> naturalAct angel loving"
      "(\<forall> x f. naturalAct x f \<longrightarrow> preservedInGlory x f)"
  shows "preservedInGlory angel knowing \<and> preservedInGlory angel loving"
  using assms by blast

lemma the_vision_of_goodness_excludes_sin:
  fixes blessed :: "'e \<Rightarrow> bool"
    and willedBy attendsToGod sinful :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> a f. blessed a \<longrightarrow> willedBy f a \<longrightarrow> attendsToGod f a)"
      "(\<forall> f a. sinful f a \<longrightarrow> willedBy f a \<and> \<not> attendsToGod f a)"
  shows "(\<forall> a. blessed a \<longrightarrow> (\<forall> f. \<not> sinful f a))"
  using assms by blast

lemma attained_grade_is_the_determinate_end:
  fixes a :: "'e"
    and granted reached :: "'e \<Rightarrow> 'f"
    and higher :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and canAdvance :: "'e \<Rightarrow> bool"
  assumes "reached a = granted a"
      "(\<forall> g. higher g (granted a) \<longrightarrow> \<not> g = granted a)"
      "canAdvance a \<longrightarrow> (\<exists> g. higher g (reached a) \<and> g = granted a)"
  shows "\<not> canAdvance a"
  using assms by metis

lemma a_created_will_has_a_rule_beyond_itself:
  fixes angel :: "'e"
    and identicalToRule whollySelfMeasured naturallyIndefectible :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. naturallyIndefectible x \<longrightarrow> whollySelfMeasured x)"
      "(\<forall> x. whollySelfMeasured x \<longrightarrow> identicalToRule x)"
      "\<not> identicalToRule angel"
  shows "\<not> naturallyIndefectible angel"
  using assms by blast

lemma envy_depends_on_the_desire_for_singular_excellence:
  fixes a :: "'e"
    and goodOfOther :: "'f"
    and envies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and seenAsObstacle :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and wantsSingularRank :: "'e \<Rightarrow> bool"
  assumes "envies a goodOfOther"
      "(\<forall> x f. envies x f \<longrightarrow> seenAsObstacle f x)"
      "(\<forall> x. seenAsObstacle goodOfOther x \<longrightarrow> wantsSingularRank x)"
  shows "wantsSingularRank a"
  using assms by blast

lemma two_readings_of_the_aspiration_to_be_like_god:
  fixes a :: "'e"
    and treatsNatureAsEnd claimsGloryByNature seeksSelfSufficiency :: "'e \<Rightarrow> bool"
  assumes "treatsNatureAsEnd a \<or> claimsGloryByNature a"
      "(\<forall> x. treatsNatureAsEnd x \<longrightarrow> seeksSelfSufficiency x)"
      "(\<forall> x. claimsGloryByNature x \<longrightarrow> seeksSelfSufficiency x)"
  shows "seeksSelfSufficiency a"
  using assms by blast

lemma a_demon_is_not_evil_by_nature:
  fixes demon hasNature naturalOrientation essentiallyEvil :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. demon x \<longrightarrow> hasNature x)"
      "(\<forall> x. hasNature x \<longrightarrow> naturalOrientation x)"
      "(\<forall> x. essentiallyEvil x \<longrightarrow> \<not> naturalOrientation x)"
  shows "(\<forall> x. demon x \<longrightarrow> \<not> essentiallyEvil x)"
  using assms by blast

lemma no_first_instant_fault_caused_by_the_creator:
  fixes angel :: "'e"
    and firstFault faultFromMaker :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. firstFault x \<longrightarrow> faultFromMaker x)"
      "\<not> faultFromMaker angel"
  shows "\<not> firstFault angel"
  using assms by blast

lemma the_early_fall_on_the_initial_grace_hypothesis:
  fixes a :: "'e"
    and firstMerit immediateGlory obstacle :: "'e \<Rightarrow> bool"
  assumes "firstMerit a"
      "(\<forall> x. firstMerit x \<longrightarrow> \<not> obstacle x \<longrightarrow> immediateGlory x)"
      "\<not> immediateGlory a"
  shows "obstacle a"
  using assms by blast

lemma two_considerations_in_ranking_the_first_fallen_angel:
  fixes higher lower :: "'e"
    and lessProne strongerMotive :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and higherRank :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "higherRank higher lower"
      "(\<forall> a b. higherRank a b \<longrightarrow> lessProne a b)"
      "(\<forall> a b. higherRank a b \<longrightarrow> strongerMotive a b)"
  shows "lessProne higher lower \<and> strongerMotive higher lower"
  using assms by blast

lemma suggestion_and_free_consent_in_the_fall:
  fixes chief follower :: "'e"
    and suggests consentsTo subjectTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and culpable :: "'e \<Rightarrow> bool"
  assumes "suggests chief follower"
      "consentsTo follower chief"
      "(\<forall> x y. suggests x y \<longrightarrow> consentsTo y x \<longrightarrow> culpable y)"
      "(\<forall> x y. culpable x \<longrightarrow> consentsTo x y \<longrightarrow> subjectTo x y)"
  shows "culpable follower \<and> subjectTo follower chief"
  using assms by blast

lemma rarity_of_what_is_contrary_to_inclination:
  fixes steadfast fallen :: "nat"
    and regular exceptional :: "'e"
    and frequency :: "'e \<Rightarrow> nat"
  assumes "frequency regular = steadfast"
      "frequency exceptional = fallen"
      "frequency exceptional < frequency regular"
  shows "fallen < steadfast"
  using assms by simp

lemma loss_of_charity_and_retention_of_natural_science:
  fixes fallen naturalCapacity naturalKnowledge charity affectiveVision :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. fallen x \<longrightarrow> naturalCapacity x)"
      "(\<forall> x. naturalCapacity x \<longrightarrow> naturalKnowledge x)"
      "(\<forall> x. fallen x \<longrightarrow> \<not> charity x)"
      "(\<forall> x. affectiveVision x \<longrightarrow> charity x)"
  shows "(\<forall> x. fallen x \<longrightarrow> naturalKnowledge x \<and> \<not> affectiveVision x)"
  using assms by blast

lemma a_fixed_angelic_choice_and_later_obstinacy:
  fixes a :: "'e"
    and first later :: "'t"
    and holdsBadEnd :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and subsequent :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "holdsBadEnd a first"
      "subsequent first later"
      "(\<forall> x t u. holdsBadEnd x t \<longrightarrow> subsequent t u \<longrightarrow> holdsBadEnd x u)"
  shows "holdsBadEnd a first \<and> holdsBadEnd a later"
  using assms by blast

lemma rational_sorrow_without_sensory_passion:
  fixes demon :: "'e"
    and frustrated rationalSorrow sensoryPassion embodied :: "'e \<Rightarrow> bool"
  assumes "frustrated demon"
      "(\<forall> x. frustrated x \<longrightarrow> rationalSorrow x)"
      "(\<forall> x. sensoryPassion x \<longrightarrow> embodied x)"
      "\<not> embodied demon"
  shows "rationalSorrow demon \<and> \<not> sensoryPassion demon"
  using assms by blast

lemma punishment_and_an_interim_providential_task:
  fixes demon :: "'e"
    and interim :: "'t"
    and punished tests :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and punitiveRole trialRole :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "punished demon interim"
      "tests demon interim"
      "(\<forall> x t. punished x t \<longrightarrow> punitiveRole x t)"
      "(\<forall> x t. tests x t \<longrightarrow> trialRole x t)"
  shows "punitiveRole demon interim \<and> trialRole demon interim"
  using assms by blast

end
