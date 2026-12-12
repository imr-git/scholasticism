theory The_Fingers_Of_One_Hand_And_The_Praise_Of_The_Saints
  imports The_Archers_Target_And_The_Measure_Of_Grace Lombard_Virtues_And_Law
begin

lemma the_fingers_of_a_hand_may_keep_their_ratio_as_the_hand_grows:
  "\<exists>(short::nat) (long::nat) (factor::nat). short < long \<and> 1 < factor \<and>
    short * (factor * long) = long * (factor * short) \<and> factor * short < factor * long"
  using proportional_growth_need_not_make_the_magnitudes_equal by blast

lemma augustines_comparison_of_courage_tests_the_prudence_in_it:
  fixes courage prudenceInCourage :: "'p \<Rightarrow> nat"
  assumes complete: "\<And>p q. courage p = courage q \<Longrightarrow> prudenceInCourage p = prudenceInCourage q"
    and wiser: "prudenceInCourage p < prudenceInCourage q"
  shows "courage p \<noteq> courage q"
proof
  assume equal: "courage p = courage q"
  from complete[OF equal] wiser show False by simp
qed

lemma a_common_rule_of_right_reason_allows_a_saint_to_excel_in_a_particular_act:
  fixes ruleOf :: "'v \<Rightarrow> 'r" and facility :: "'v \<Rightarrow> nat"
  assumes common: "\<And>v. ruleOf v = prudent" and preference: "facility first < facility second"
  shows "(ruleOf first = ruleOf second \<and> facility first \<noteq> facility second) \<and>
    \<not> (\<forall>x y. ruleOf x = ruleOf y \<longrightarrow> facility x = facility y)"
proof -
  have diverse: "facility first \<noteq> facility second" using preference by simp
  have contrast: "ruleOf first = ruleOf second \<and> facility first \<noteq> facility second"
    by (rule common_prudence_does_not_equalize_facility[where ruleOf=ruleOf and inclination=facility and a=first and b=second and prudence=prudent, OF common[of first] common[of second] diverse])
  from contrast have equal: "ruleOf first = ruleOf second" by blast
  have counter: "\<not> (\<forall>x y. ruleOf x = ruleOf y \<longrightarrow> facility x = facility y)"
    by (rule equal_habits_can_be_distinguished_in_their_outward_exercise[where habit=ruleOf and exercise=facility and first=first and second=second, OF equal diverse])
  from contrast counter show ?thesis by blast
qed

lemma a_particular_gift_is_consistent_with_every_virtue_following_a_common_measure:
  "\<exists>(particular :: bool \<Rightarrow> bool) (formal :: bool \<Rightarrow> bool \<Rightarrow> nat).
    particular True \<and> \<not> particular False \<and>
    (\<forall>p a b. formal p a = formal p b) \<and> (\<forall>v. formal False v < formal True v)"
  by (rule exI[where x="\<lambda>p. p = True"],
    rule exI[where x="\<lambda>p v. if p then (2::nat) else 1"], simp)

lemma distinct_virtues_may_be_especially_praised_in_two_saints_with_the_same_formal_measure:
  "\<exists>(ease :: bool \<Rightarrow> bool \<Rightarrow> nat) (judgment :: bool \<Rightarrow> nat).
    ease True False < ease True True \<and> ease False True < ease False False \<and>
    judgment True = judgment False"
  by (rule exI[where x="\<lambda>p v. if p = v then (2::nat) else 1"],
    rule exI[where x="\<lambda>p. 1::nat"], simp)

lemma the_rank_of_charity_in_kind_and_proportional_growth_answer_different_questions:
  fixes rank :: "'v \<Rightarrow> nat"
  assumes "rank faith < rank charity" "rank hope < rank charity" "0 < scale"
  shows "scale * rank faith < scale * rank charity \<and> scale * rank hope < scale * rank charity"
  using assms by simp

lemma equal_firmness_can_accompany_unequal_courage_when_discretion_is_constitutive:
  fixes less more rectitude firmness moderation :: nat
  assumes distinction: "less < more"
  shows "snd (less, rectitude, firmness, moderation) = snd (more, rectitude, firmness, moderation) \<and>
    (less, rectitude, firmness, moderation) \<noteq> (more, rectitude, firmness, moderation)"
  using distinction by simp

end
