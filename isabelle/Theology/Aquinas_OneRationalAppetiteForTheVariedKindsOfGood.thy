theory Aquinas_OneRationalAppetiteForTheVariedKindsOfGood
  imports Aquinas_TheObjectOfWillingAndTheDirectionOfAttention
begin

lemma the_desire_for_wisdom_and_for_a_sensible_good_need_not_belong_to_the_same_kind_of_mental_operation:
  fixes wisdom food :: "'kind"
    and sought sensible intelligible :: "'kind \<Rightarrow> bool"
  assumes "sought wisdom \<and> intelligible wisdom \<and> \<not> sensible wisdom"
    "sought food \<and> sensible food"
  shows "(sought wisdom \<and> sought food \<and> wisdom \<noteq> food) \<and> \<not> (\<forall> x. sought x \<longrightarrow> sensible x)"
  using assms by metis

lemma a_reasoned_resolve_to_oppose_vice_can_bear_the_name_anger_without_the_bodily_perturbation_of_a_passion:
  fixes resolve passion :: "'kind"
    and calledAnger disturbed opposesVice :: "'kind \<Rightarrow> bool"
  assumes "calledAnger resolve \<and> opposesVice resolve \<and> \<not> disturbed resolve"
    "calledAnger passion \<and> disturbed passion"
  shows "(calledAnger resolve \<and> calledAnger passion \<and> resolve \<noteq> passion) \<and> \<not> (\<forall> x. calledAnger x \<longrightarrow> disturbed x)"
  using assms by metis

lemma the_distinct_aims_of_charity_and_hope_do_not_by_themselves_require_two_intellectual_appetites:
  fixes charity hope :: "'person"
    and will :: "'kind"
    and bearer aspect :: "'person \<Rightarrow> 'kind"
  assumes "bearer charity = will \<and> bearer hope = will"
    "aspect charity \<noteq> aspect hope"
  shows "(bearer charity = bearer hope \<and> charity \<noteq> hope) \<and> \<not> (\<forall> x y. bearer x = bearer y \<longrightarrow> aspect x = aspect y)"
  using assms by metis

lemma an_operation_which_requires_a_bodily_organ_cannot_be_assigned_to_a_soul_considered_apart_under_the_same_description:
  fixes separateState :: "'kind"
    and hasOrgan exercisesSensory :: "'kind \<Rightarrow> bool"
  assumes "\<not> hasOrgan separateState"
    "\<forall> s. exercisesSensory s \<longrightarrow> hasOrgan s"
  shows "\<not> exercisesSensory separateState \<and> \<not> (\<forall> s. \<not> hasOrgan s \<longrightarrow> exercisesSensory s)"
  using assms by blast

lemma the_distinction_between_reasoned_wish_and_nonrational_desire_and_anger_does_not_remove_the_latter_acts_from_the_human_soul:
  fixes wish craving anger :: "'kind"
    and one :: "'person"
    and belongs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and rational :: "'kind \<Rightarrow> bool"
  assumes "belongs one wish \<and> belongs one craving \<and> belongs one anger"
    "rational wish \<and> \<not> rational craving \<and> \<not> rational anger"
  shows "(belongs one craving \<and> belongs one anger \<and> rational wish) \<and> (wish \<noteq> craving \<and> wish \<noteq> anger)"
  using assms by metis

lemma differences_between_white_and_black_do_not_multiply_sight_when_the_formal_object_is_colour:
  fixes white black :: "'person"
    and coloured :: "'kind"
    and formalObject specific :: "'person \<Rightarrow> 'kind"
    and facultyFor :: "'kind \<Rightarrow> 'person"
  assumes "formalObject white = coloured \<and> formalObject black = coloured"
    "specific white \<noteq> specific black"
  shows "facultyFor (formalObject white) = facultyFor (formalObject black) \<and> white \<noteq> black"
  using assms by metis

lemma the_distinction_between_the_pleasant_and_the_arduous_can_survive_in_sense_while_one_rational_appetite_reaches_both:
  fixes pleasant arduous :: "'person"
    and good :: "'kind"
    and rationalAspect sensoryAspect :: "'person \<Rightarrow> 'kind"
    and facultyFor :: "'kind \<Rightarrow> 'person"
  assumes "rationalAspect pleasant = good"
    "rationalAspect arduous = good"
    "sensoryAspect pleasant \<noteq> sensoryAspect arduous"
  shows "facultyFor (rationalAspect pleasant) = facultyFor (rationalAspect arduous) \<and> sensoryAspect pleasant \<noteq> sensoryAspect arduous"
  proof -
  note h = distinct_sensory_aspects_share_one_rational_appetite[where pleasant=pleasant and arduous=arduous and universalGood=good and intelligibleAspect=rationalAspect and facultyFor=facultyFor, OF assms(1-2)]
  show ?thesis using h assms(3) by blast
qed

lemma attributing_an_affection_to_an_angel_or_to_god_does_not_imply_a_bodily_passion_in_its_subject:
  fixes angel :: "'person"
    and affection bodilyPassion embodied :: "'person \<Rightarrow> bool"
  assumes "affection angel"
    "\<not> embodied angel"
    "\<forall> x. bodilyPassion x \<longrightarrow> embodied x"
  shows "(affection angel \<and> \<not> bodilyPassion angel) \<and> \<not> (\<forall> x. affection x \<longrightarrow> bodilyPassion x)"
  using assms by blast

lemma the_same_will_can_seek_a_good_and_oppose_an_evil_after_rational_judgment:
  fixes seek resist :: "'person"
    and will :: "'kind"
    and bearer :: "'person \<Rightarrow> 'kind"
    and seeksGood opposesEvil :: "'person \<Rightarrow> bool"
  assumes "seeksGood seek \<and> opposesEvil resist"
    "\<not> opposesEvil seek"
    "bearer seek = will \<and> bearer resist = will"
  shows "(seeksGood seek \<and> opposesEvil resist \<and> seek \<noteq> resist) \<and> bearer seek = bearer resist"
  using assms by metis

lemma priority_of_nature_does_not_entail_an_interval_in_which_the_soul_exercises_sensitive_powers_before_its_union:
  fixes principle union :: "'kind"
    and start priority :: "'kind \<Rightarrow> nat"
  assumes "start principle = start union"
    "priority principle < priority union"
  shows "(priority principle < priority union \<and> \<not> start principle < start union) \<and> \<not> (\<forall> a b. priority a < priority b \<longrightarrow> start a < start b)"
  proof -
  have n: "\<not> start principle < start union" using assms(1) by simp
  show ?thesis using n assms(2) by blast
qed

end
