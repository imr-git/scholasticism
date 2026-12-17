theory Aquinas_Providence
  imports Aquinas_Will
begin

lemma desire_and_joy_presuppose_love:
  fixes desired enjoyed loved :: "'e \<Rightarrow> bool"
  assumes "(\<exists> x. desired x \<or> enjoyed x)"
      "(\<forall> x. desired x \<longrightarrow> loved x)"
      "(\<forall> x. enjoyed x \<longrightarrow> loved x)"
  shows "(\<exists> x. loved x)"
  using assms by blast

lemma creative_love_of_existing_things:
  fixes existence :: "'e \<Rightarrow> 'f"
    and occurs :: "'e \<Rightarrow> bool"
    and goodFor willedFor :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. occurs x \<longrightarrow> goodFor (existence x) x)"
      "(\<forall> x. occurs x \<longrightarrow> willedFor (existence x) x)"
  shows "(\<forall> x. occurs x \<longrightarrow> (\<exists> g. goodFor g x \<and> willedFor g x))"
  using assms by blast

lemma unequal_gifts_with_an_undivided_act:
  fixes a b :: "'e"
    and volition :: "'e \<Rightarrow> 'f"
    and received willedGood :: "'e \<Rightarrow> 'g"
    and greater :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "volition a = volition b"
      "greater (received a) (received b)"
      "(\<forall> x. willedGood x = received x)"
  shows "volition a = volition b \<and> greater (willedGood a) (willedGood b)"
  using assms by simp

lemma greater_good_entails_greater_love_as_to_effect:
  fixes given intended :: "'e \<Rightarrow> 'f"
    and exceeds :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and lovedMore :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. intended x = given x)"
      "(\<forall> a b. exceeds (intended a) (intended b) \<longrightarrow> lovedMore a b)"
  shows "(\<forall> a b. exceeds (given a) (given b) \<longrightarrow> lovedMore a b)"
  using assms by simp

lemma distributive_justice_without_exchange:
  fixes creature :: "'e \<Rightarrow> bool"
    and proportionate :: "'e \<Rightarrow> bool"
    and repays previouslyGiven :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> proportionate x)"
      "(\<forall> x. repays x \<longrightarrow> previouslyGiven x)"
      "(\<forall> x. \<not> previouslyGiven x)"
  shows "((\<forall> x. creature x \<longrightarrow> proportionate x)) \<and> ((\<forall> x. \<not> repays x))"
  using assms by blast

lemma justice_as_conformity_to_wisdom:
  fixes wisdom :: "'f"
    and just :: "'e \<Rightarrow> bool"
    and orderedBy agreesWith :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. just x \<longrightarrow> orderedBy x wisdom)"
      "(\<forall> x f. orderedBy x f \<longrightarrow> agreesWith x f)"
  shows "(\<forall> x. just x \<longrightarrow> agreesWith x wisdom)"
  using assms by blast

lemma mercy_in_the_effect_of_removing_defect:
  fixes defect :: "'e \<Rightarrow> bool"
    and lacks supplied :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and relieved :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. defect x \<longrightarrow> (\<exists> p. lacks x p))"
      "(\<forall> x p. lacks x p \<longrightarrow> supplied x p \<longrightarrow> relieved x)"
  shows "(\<forall> x. defect x \<longrightarrow> ((\<forall> p. lacks x p \<longrightarrow> supplied x p)) \<longrightarrow> relieved x)"
  using assms by blast

lemma a_claim_upon_a_gift_ultimately_has_a_free_ground:
  fixes claim :: "'e"
    and priorGround :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and gratuitous :: "'e \<Rightarrow> bool"
  assumes "wfP priorGround"
      "(\<forall> x. (\<not> (\<exists> p. priorGround p x)) \<longrightarrow> gratuitous x)"
  shows "(\<exists> r. in_series priorGround r claim \<and> gratuitous r)"
  using assms series_has_first[of priorGround claim] by blast

lemma order_to_an_end_preexists_in_the_divine_intellect:
  fixes order :: "'e"
    and plan :: "'e \<Rightarrow> 'f"
    and good created :: "'e \<Rightarrow> bool"
    and presentToIntellect :: "'f \<Rightarrow> bool"
  assumes "good order"
      "(\<forall> x. good x \<longrightarrow> created x)"
      "(\<forall> x. created x \<longrightarrow> presentToIntellect (plan x))"
  shows "created order \<and> presentToIntellect (plan order)"
  using assms by blast

lemma singulars_fall_under_providence:
  fixes singular creature caused orderedToEnd :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. singular x \<longrightarrow> creature x)"
      "(\<forall> x. creature x \<longrightarrow> caused x)"
      "(\<forall> x. caused x \<longrightarrow> orderedToEnd x)"
  shows "(\<forall> x. singular x \<longrightarrow> orderedToEnd x)"
  using assms by blast

lemma direct_planning_and_mediated_execution:
  fixes effect :: "'e \<Rightarrow> bool"
    and inPlan :: "'e \<Rightarrow> bool"
    and empowered effects :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. effect x \<longrightarrow> inPlan x)"
      "(\<exists> c x. effect x \<and> empowered c x)"
      "(\<forall> c x. empowered c x \<longrightarrow> effects c x)"
  shows "(\<exists> x c. inPlan x \<and> empowered c x \<and> effects c x)"
  using assms by blast

lemma providence_orders_different_modes_of_event:
  fixes plannedNec plannedCont occursNec occursCont :: "'e \<Rightarrow> bool"
    and assigned :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and necessary contingent :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. plannedNec x \<longrightarrow> (\<exists> c. assigned c x \<and> necessary c))"
      "(\<forall> x. plannedCont x \<longrightarrow> (\<exists> c. assigned c x \<and> contingent c))"
      "(\<forall> c x. assigned c x \<longrightarrow> (necessary c \<longrightarrow> occursNec x) \<and> (contingent c \<longrightarrow> occursCont x))"
  shows "((\<forall> x. plannedNec x \<longrightarrow> occursNec x)) \<and> ((\<forall> x. plannedCont x \<longrightarrow> occursCont x))"
  using assms by blast

end
