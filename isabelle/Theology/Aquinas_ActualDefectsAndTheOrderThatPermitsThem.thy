theory Aquinas_ActualDefectsAndTheOrderThatPermitsThem
  imports Aquinas_EvilAsPrivationAndAsAMoralDifference
begin

lemma excluding_a_defect_from_both_positive_things_and_sheer_nothing_would_exclude_it_only_under_an_exhaustive_dichotomy:
  fixes defect :: "'kind"
    and found positive sheerNothing :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. found x \<longrightarrow> positive x \<or> sheerNothing x"
    "\<not> positive defect \<and> \<not> sheerNothing defect"
  shows "\<not> found defect \<and> \<not> (found defect \<and> \<not> positive defect)"
  using assms by blast

lemma inferring_a_subsisting_thing_from_a_true_attribution_requires_taking_the_copula_in_the_categorial_sense:
  fixes loss :: "'kind"
    and trulyAttributed positive thing :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. positive x \<longleftrightarrow> thing x"
    "\<forall> x. trulyAttributed x \<longrightarrow> positive x"
    "\<not> thing loss"
  shows "\<not> trulyAttributed loss \<and> \<not> positive loss"
  using assms by blast

lemma a_whole_can_be_required_to_exclude_every_local_defect_only_under_a_partwise_measure_of_its_optimum:
  fixes world :: "'kind"
    and part :: "'person"
    and belongs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and loss :: "'person \<Rightarrow> bool"
    and optimal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. optimal w \<longrightarrow> (\<forall> p. belongs p w \<longrightarrow> \<not> loss p)"
    "belongs part world \<and> loss part"
  shows "\<not> optimal world \<and> \<not> (\<forall> p. belongs p world \<longrightarrow> \<not> loss p)"
  using assms by blast

lemma an_actual_just_punishment_supplies_the_offense_presupposed_by_its_own_description:
  fixes penalty :: "'kind"
    and imposed :: "'kind \<Rightarrow> bool"
    and offense :: "'person \<Rightarrow> bool"
    and forDeed :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "imposed penalty"
    "\<forall> p. imposed p \<longrightarrow> (\<exists> x. forDeed p x \<and> offense x)"
  shows "(\<exists> x. forDeed penalty x \<and> offense x) \<and> \<not> (\<forall> x. \<not> offense x)"
  using assms by blast

lemma actual_corruption_requires_an_occurrence_in_addition_to_the_existence_of_a_fallible_good:
  fixes bearer :: "'person"
    and vulnerable :: "'person \<Rightarrow> bool"
    and due holds :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and evilIn :: "'person \<Rightarrow> bool"
  assumes "vulnerable bearer"
    "\<forall> x. vulnerable x \<longrightarrow> (\<exists> p. due x p \<and> \<not> holds x p)"
    "\<forall> x p. due x p \<longrightarrow> \<not> holds x p \<longrightarrow> evilIn x"
  shows "(\<exists> p. due bearer p \<and> \<not> holds bearer p) \<and> (\<exists> x. evilIn x)"
  using assms by blast

lemma a_possible_history_with_a_loss_does_not_supply_an_actual_loss_in_a_different_history:
  fixes actual alternative :: "'kind"
    and available loss :: "'kind \<Rightarrow> bool"
  assumes "available actual \<and> available alternative"
    "\<not> loss actual \<and> loss alternative"
  shows "(\<exists> h. available h \<and> loss h) \<and> (actual \<noteq> alternative \<and> \<not> loss actual)"
  using assms by metis

lemma the_absence_of_a_due_capacity_differs_from_its_possession_and_from_the_absence_of_any_subject_entitled_to_it:
  fixes eye :: "'person"
    and sight :: "'kind"
    and due present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "due eye sight \<and> \<not> present eye sight"
  shows "\<not> present eye sight \<and> \<not> (\<forall> x. \<not> due x sight)"
  using assms by blast

lemma blindness_can_be_truly_predicated_of_an_eye_even_if_it_adds_no_positive_form_to_the_eye:
  fixes eye :: "'person"
    and due sees trulyBlind positiveBlindForm :: "'person \<Rightarrow> bool"
  assumes "due eye \<and> \<not> sees eye"
    "\<forall> p. trulyBlind p \<longleftrightarrow> due p \<and> \<not> sees p"
    "\<forall> p. trulyBlind p \<longrightarrow> \<not> positiveBlindForm p"
  shows "(trulyBlind eye \<and> \<not> positiveBlindForm eye) \<and> \<not> (\<forall> p. trulyBlind p \<longrightarrow> positiveBlindForm p)"
  using assms by blast

lemma providence_that_preserves_created_modes_leaves_room_for_both_defectible_and_indefectible_goods:
  fixes world :: "'person"
    and particular :: "'kind"
    and partOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and indefectible specialFunction :: "'kind \<Rightarrow> bool"
  assumes "partOf particular world"
    "specialFunction particular"
    "\<forall> p. indefectible p \<longrightarrow> \<not> specialFunction p"
  shows "(\<exists> p. partOf p world \<and> \<not> indefectible p) \<and> \<not> (\<forall> p. partOf p world \<longrightarrow> indefectible p)"
  using an_animal_with_only_eyes_would_lose_a_capacity_needed_for_its_good_as_a_whole[where animal=world and needed=particular and partOf=partOf and eye=indefectible and otherFunction=specialFunction] assms by blast

lemma some_goods_of_response_cannot_occur_if_every_wrong_that_would_call_for_them_is_excluded:
  fixes rectifies endures injury :: "'kind \<Rightarrow> bool"
    and responseTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> r. rectifies r \<longrightarrow> (\<exists> i. injury i \<and> responseTo r i)"
    "\<forall> r. endures r \<longrightarrow> (\<exists> i. injury i \<and> responseTo r i)"
  shows "(\<forall> r. rectifies r \<or> endures r \<longrightarrow> (\<exists> i. injury i)) \<and> ((\<forall> i. \<not> injury i) \<longrightarrow> (\<forall> r. \<not> (rectifies r \<or> endures r)))"
  using assms by blast

lemma the_distance_of_evil_from_the_good_and_its_distance_from_nonbeing_are_different_comparisons:
  fixes evilFromGood evilFromNothing nothingFromGood :: "nat"
  assumes "evilFromGood = 2 \<and> evilFromNothing = 1 \<and> nothingFromGood = 1"
  shows "nothingFromGood < evilFromGood \<and> \<not> (evilFromGood < evilFromNothing)"
  using assms by auto

end
