theory Aquinas_SupplementImmunityAndPerception
  imports Aquinas_SupplementPassionAndDominion
begin

lemma universal_incapacity_to_suffer_gives_equivalence_of_the_privations_for_every_pair:
  fixes susceptible :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. \<not> susceptible x"
  shows "\<forall> a b. (\<not> susceptible a \<longleftrightarrow> \<not> susceptible b)"
  using assms by auto

lemma two_empty_classes_of_injurious_events_have_identical_membership:
  fixes harmsFirst harmsSecond :: "'kind \<Rightarrow> bool"
  assumes "\<not> (\<exists> e. harmsFirst e)"
    "\<not> (\<exists> e. harmsSecond e)"
  shows "\<forall> e. harmsFirst e \<longleftrightarrow> harmsSecond e"
  using assms by auto

lemma absence_of_any_admixture_gives_no_ranking_by_residual_passibility:
  fixes first second :: "nat"
    and rankByResidue :: "nat \<Rightarrow> nat"
  assumes "first = 0"
    "second = 0"
  shows "rankByResidue first = rankByResidue second"
  using assms by auto

lemma a_strictly_proportional_reward_distinguishes_unequal_merits:
  fixes first second :: "nat"
    and reward :: "nat \<Rightarrow> nat"
  assumes "first < second"
    "\<forall> i j. i < j \<longrightarrow> reward i < reward j"
  shows "reward first \<noteq> reward second"
  using assms(1) assms(2)[rule_format, of first second] by arith

lemma variation_in_clarity_requires_a_comparability_premise_to_yield_variation_in_impassibility:
  fixes first second :: "'person"
    and brightness cause :: "'person \<Rightarrow> nat"
  assumes "brightness first < brightness second"
    "\<forall> x y. brightness x < brightness y \<longrightarrow> cause x < cause y"
  shows "cause first \<noteq> cause second"
  using assms(1) assms(2)[rule_format, of first second] by arith

lemma two_unequal_causes_can_each_exclude_every_injurious_force_in_the_same_domain:
  fixes ceiling weaker stronger :: "nat"
    and force :: "nat \<Rightarrow> nat"
  assumes "\<forall> e. force e \<le> ceiling"
    "ceiling \<le> weaker"
    "weaker < stronger"
  shows "(\<forall> e. \<not> weaker < force e) \<and> (\<forall> e. \<not> stronger < force e) \<and> weaker \<noteq> stronger"
  proof -
    have bounds: "force e \<le> weaker" "force e \<le> stronger" for e using assms(1)[rule_format, of e] assms(2,3) by arith+
    have exclusions: "\<not> weaker < force e \<and> \<not> stronger < force e" for e using bounds(1)[of e] bounds(2)[of e] by arith
    with assms(3) show ?thesis by (metis less_irrefl)
  qed

lemma equal_incapacity_in_the_gloss_leaves_unequal_governing_causes_possible:
  fixes bound lower higher :: "nat"
    and force :: "nat \<Rightarrow> nat"
  assumes "\<forall> e. force e \<le> bound"
    "bound \<le> lower"
    "lower < higher"
  shows "(\<forall> e. (lower < force e \<longleftrightarrow> higher < force e)) \<and> lower \<noteq> higher"
  using two_unequal_causes_can_each_exclude_every_injurious_force_in_the_same_domain[where ceiling=bound and weaker=lower and stronger=higher and force=force] assms by blast

lemma adding_obstructions_to_a_fully_blocked_light_path_does_not_make_its_transmission_less_than_zero:
  fixes light first extra :: "nat"
  assumes "light \<le> first"
    "0 < extra"
  shows "light - first = 0 \<and> light - (first + extra) = 0 \<and> first < first + extra"
  using assms by arith

lemma approach_to_a_positive_terminus_supplies_an_order_even_where_no_contrary_remains:
  fixes lower higher goal :: "nat"
  assumes "lower < higher \<and> higher \<le> goal"
  shows "goal - higher < goal - lower"
  using assms by arith

lemma aristotles_description_of_sensing_as_passive_excludes_sensation_only_if_every_reception_is_an_injury:
  fixes senses receives harmful :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. senses e \<longrightarrow> receives e"
    "\<forall> e. receives e \<longrightarrow> harmful e"
    "\<forall> e. \<not> harmful e"
  shows "\<forall> e. \<not> senses e"
  using assms by auto

lemma prior_material_alteration_would_preclude_sensation_if_it_were_a_necessary_condition_of_intentional_reception:
  fixes material intentional senses :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. intentional e \<longrightarrow> material e"
    "\<forall> e. senses e \<longrightarrow> intentional e"
    "\<forall> e. \<not> material e"
  shows "\<forall> e. \<not> senses e"
  using assms by auto

lemma excluding_all_fresh_judgment_would_exclude_every_new_sensory_reception_that_issues_in_judgment:
  fixes sensation newJudgment :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. sensation e \<longrightarrow> newJudgment e"
    "\<forall> e. \<not> newJudgment e"
  shows "\<not> (\<exists> e. sensation e)"
  using assms by auto

lemma a_shared_exhausted_resource_would_leave_no_capacity_for_sensory_activity:
  fixes budget intellectual sensory :: "nat"
  assumes "intellectual = budget"
    "intellectual + sensory \<le> budget"
  shows "sensory = 0"
  using assms by arith

lemma johns_every_eye_provides_a_witness_of_actual_sight:
  fixes witness :: "'person"
    and sees senses :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. sees x"
    "\<forall> x. sees x \<longrightarrow> senses x"
  shows "\<exists> x. senses x"
  using assms by auto

lemma actual_motion_supports_actual_sense_only_with_the_contrarys_connection_between_marks_of_life:
  fixes blessed :: "'person"
    and moves alive senses :: "'person \<Rightarrow> bool"
  assumes "moves blessed \<and> alive blessed"
    "\<forall> x. alive x \<longrightarrow> moves x \<longrightarrow> senses x"
  shows "\<exists> x. moves x \<and> senses x"
  using assms by auto

lemma full_waking_perfection_excludes_the_unexercised_sensibility_compared_to_sleep:
  fixes risen :: "'kind"
    and fullyAwake dormant senses :: "'kind \<Rightarrow> bool"
  assumes "fullyAwake risen"
    "\<forall> k. dormant k \<longrightarrow> \<not> fullyAwake k"
    "senses risen \<or> dormant risen"
  shows "senses risen"
  using assms by auto

lemma a_wholly_outgoing_act_cannot_be_the_same_receptive_sensory_power_under_the_species_preservation_premise:
  fixes sight :: "'kind"
    and outwardOnly receptive samePower :: "'kind \<Rightarrow> bool"
  assumes "samePower sight"
    "\<forall> k. samePower k \<longrightarrow> receptive k"
    "\<forall> k. outwardOnly k \<longrightarrow> \<not> receptive k"
  shows "\<not> outwardOnly sight"
  using assms by auto

lemma an_inner_image_without_an_external_object_cannot_supply_the_articles_criterion_for_external_sensation:
  fixes image :: "'kind"
    and appears externalObject sense :: "'kind \<Rightarrow> bool"
  assumes "appears image \<and> \<not> externalObject image"
    "\<forall> e. sense e \<longrightarrow> externalObject e"
  shows "(\<exists> e. appears e \<and> \<not> sense e) \<and> \<not> sense image"
  using assms by auto

lemma reception_of_an_external_sensible_quality_can_yield_perception_without_the_organ_acquiring_that_quality:
  fixes object pupil :: "'kind"
    and white :: "'kind \<Rightarrow> bool"
    and receivesFrom sees :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "white object"
    "receivesFrom pupil object \<and> \<not> white pupil"
    "\<forall> organ source. receivesFrom organ source \<longrightarrow> white source \<longrightarrow> sees organ source"
  shows "sees pupil object \<and> \<not> white pupil \<and> object \<noteq> pupil"
  using assms(1,2) assms(3)[rule_format, of pupil object] by auto

lemma the_governance_argument_preserves_receptive_sensation_while_excluding_the_injury_that_displaces_form:
  fixes event :: "'kind"
    and harms displaces weakens receives senses :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. \<not> weakens k"
    "\<forall> k. harms k \<longrightarrow> displaces k"
    "\<forall> k. displaces k \<longrightarrow> weakens k"
    "receives event"
    "\<forall> k. receives k \<longrightarrow> senses k"
  shows "senses event \<and> (\<forall> k. \<not> harms k)"
  using unbroken_dominion_excludes_every_harmful_alteration_that_would_displace_the_bodys_proper_form[where receiving=event and harms=harms and displaces=displaces and weakens=weakens and receptive=receives] assms by blast

lemma priority_in_double_reception_does_not_make_material_change_necessary_for_intentional_reception_alone:
  fixes air object :: "'kind"
    and material intentional :: "'kind \<Rightarrow> bool"
  assumes "intentional air \<and> \<not> material air"
    "material object \<and> \<not> intentional object"
  shows "\<not> (\<forall> k. intentional k \<longrightarrow> material k) \<and> \<not> (\<forall> k. material k \<longrightarrow> intentional k)"
  using assms by auto

lemma seeing_an_already_known_object_can_add_a_sensory_judgment_without_adding_an_intellectual_judgment:
  fixes fact :: "'kind"
    and freshlySeen knownBefore newlyLearned sensoryJudgment :: "'kind \<Rightarrow> bool"
  assumes "freshlySeen fact \<and> knownBefore fact"
    "\<forall> x. freshlySeen x \<longrightarrow> sensoryJudgment x"
    "\<forall> x. knownBefore x \<longrightarrow> \<not> newlyLearned x"
  shows "sensoryJudgment fact \<and> \<not> newlyLearned fact"
  using assms by auto

lemma attention_to_an_instance_can_support_attention_to_the_principle_that_explains_it:
  fixes sample rule :: "'kind"
    and attending :: "'kind \<Rightarrow> bool"
    and understoodThrough :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "attending sample \<and> understoodThrough sample rule"
    "\<forall> x y. attending x \<longrightarrow> understoodThrough x y \<longrightarrow> attending y"
  shows "attending sample \<and> attending rule"
  using assms by auto

lemma simultaneous_intense_operations_fit_when_each_faculty_has_its_own_sufficient_capacity:
  fixes intellect sense budgetI budgetS :: "nat"
  assumes "intellect = budgetI"
    "sense = budgetS"
    "0 < budgetS"
  shows "intellect + sense = budgetI + budgetS \<and> budgetI < intellect + sense"
  using assms by arith

end
