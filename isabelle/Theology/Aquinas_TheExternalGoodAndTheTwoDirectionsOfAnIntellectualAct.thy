theory Aquinas_TheExternalGoodAndTheTwoDirectionsOfAnIntellectualAct
  imports Aquinas_NaturalInclinationSensibleAppetiteAndTheWill
begin

lemma the_two_forms_offered_as_causes_of_inclination_do_not_identify_the_power_of_inclination_without_an_exhaustive_identity_rule:
  fixes nature species will :: "'kind"
    and reachesExternalAsAppetite :: "'kind \<Rightarrow> bool"
  assumes "reachesExternalAsAppetite will"
    "\<not> reachesExternalAsAppetite nature \<and> \<not> reachesExternalAsAppetite species"
  shows "\<not> (will = nature \<or> will = species)"
  using assms by metis

lemma coextension_of_the_good_and_the_true_identifies_the_powers_only_if_their_material_ranges_determine_the_powers:
  fixes understanding will :: "'person"
    and good trueOf :: "'kind \<Rightarrow> bool"
    and rangesOver :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. good x \<longleftrightarrow> trueOf x"
    "\<forall> x. rangesOver understanding x \<longleftrightarrow> trueOf x"
    "\<forall> x. rangesOver will x \<longleftrightarrow> good x"
    "\<forall> f g. (\<forall> x. rangesOver f x \<longleftrightarrow> rangesOver g x) \<longrightarrow> f = g"
  shows "understanding = will"
  using assms by blast

lemma the_fact_that_white_is_a_color_preserves_its_visibility_but_does_not_supply_a_general_identity_criterion_for_faculties:
  fixes white truth :: "'kind"
    and color visible good intelligible :: "'kind \<Rightarrow> bool"
  assumes "color white"
    "\<forall> x. color x \<longrightarrow> visible x"
    "intelligible truth \<and> good truth"
  shows "visible white \<and> (\<exists> x. intelligible x \<and> good x)"
  using assms by blast

lemma the_intellects_apprehension_of_an_evil_as_evil_separates_its_object_from_the_object_of_will_in_that_same_respect:
  fixes intellect will :: "'person"
    and evil :: "'kind"
    and operatesOn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and underGood :: "'kind \<Rightarrow> bool"
  assumes "operatesOn intellect evil"
    "\<forall> x. operatesOn will x \<longrightarrow> underGood x"
    "\<not> underGood evil"
  shows "intellect \<noteq> will \<and> \<not> (\<forall> x. operatesOn intellect x \<longrightarrow> operatesOn will x)"
  using assms by metis

lemma a_created_will_that_reaches_an_infinite_good_outside_its_nature_cannot_be_identified_with_that_nature_under_the_containment_criterion:
  fixes nature will :: "'person"
    and infiniteGood :: "'kind"
    and reaches contained :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "reaches will infiniteGood"
    "\<not> contained nature infiniteGood"
    "nature = will \<longrightarrow> (\<forall> g. reaches will g \<longrightarrow> contained nature g)"
  shows "nature \<noteq> will \<and> (\<exists> g. reaches will g \<and> \<not> contained nature g)"
  using assms by blast

lemma the_distinct_termini_of_reception_and_outward_inclination_distinguish_the_two_created_powers:
  fixes intellect will :: "'person"
    and knower external endOfDesire endOfKnowledge :: "'kind"
    and goodAt trueAt :: "'kind \<Rightarrow> bool"
    and direction :: "'person \<Rightarrow> 'kind"
  assumes "endOfDesire = external"
    "endOfKnowledge = knower"
    "goodAt endOfDesire \<and> trueAt endOfKnowledge"
    "knower \<noteq> external"
    "direction intellect = endOfKnowledge"
    "direction will = endOfDesire"
  shows "intellect \<noteq> will \<and> (goodAt external \<and> trueAt knower)"
  using a_desired_object_and_a_known_object_have_their_respective_termini_in_different_subjects[where knower=knower and objectOfDesire=external and endOfDesire=endOfDesire and endOfKnowledge=endOfKnowledge and goodAt=goodAt and trueAt=trueAt] different_formal_directions_of_intellect_and_will[where intellect=intellect and will=will and direction=direction and receptive=endOfKnowledge and outward=endOfDesire] assms by metis

lemma divine_simplicity_and_the_containment_of_the_universal_good_remove_the_two_created_conditions_for_distinct_powers:
  fixes intellect will nature :: "'person"
    and divineGood :: "'kind"
    and sought :: "'kind \<Rightarrow> bool"
    and orderedTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intellect = nature \<and> will = nature"
    "\<forall> g. sought g \<longrightarrow> orderedTo g divineGood"
  shows "intellect = will \<and> \<not> (\<exists> g. sought g \<and> \<not> orderedTo g divineGood)"
  using assms by metis

lemma sustaining_its_own_existence_by_its_substantial_form_does_not_supply_the_further_principle_of_movement_toward_a_place:
  fixes body :: "'person"
    and form weight :: "'kind"
    and sustains localPrinciple :: "'person \<Rightarrow> 'kind"
  assumes "sustains body = form"
    "localPrinciple body = weight"
    "form \<noteq> weight"
  shows "sustains body \<noteq> localPrinciple body \<and> \<not> (\<forall> b. sustains b = localPrinciple b)"
  using assms by metis

lemma identity_of_the_underlying_object_is_compatible_with_different_powers_when_their_formal_accounts_differ:
  fixes intellect will :: "'person"
    and materialObject formalAccount :: "'person \<Rightarrow> 'kind"
    and truth good :: "'kind"
  assumes "materialObject intellect = materialObject will"
    "formalAccount intellect = truth \<and> formalAccount will = good"
    "truth \<noteq> good"
  shows "intellect \<noteq> will \<and> \<not> (\<forall> f g. materialObject f = materialObject g \<longrightarrow> f = g)"
  using different_formal_directions_of_intellect_and_will[where intellect=intellect and will=will and direction=formalAccount and receptive=truth and outward=good] assms by blast

lemma the_good_can_be_understood_as_true_and_truth_can_be_desired_as_good_without_reversing_the_formal_accounts_of_the_two_powers:
  fixes desirableTruth understoodGood :: "'kind"
    and trueOf good availableToIntellect availableToWill :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. good x \<longleftrightarrow> trueOf x"
    "trueOf desirableTruth \<and> good understoodGood"
    "\<forall> x. trueOf x \<longrightarrow> availableToIntellect x"
    "\<forall> x. good x \<longrightarrow> availableToWill x"
  shows "availableToIntellect understoodGood \<and> availableToWill desirableTruth"
  using assms by blast

end
