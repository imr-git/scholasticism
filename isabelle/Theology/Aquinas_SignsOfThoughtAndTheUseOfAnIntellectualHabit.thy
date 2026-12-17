theory Aquinas_SignsOfThoughtAndTheUseOfAnIntellectualHabit
  imports Aquinas_PredictionFromACauseAndKnowledgeOfTheFutureInItself
begin

lemma similarity_in_the_absence_of_marriage_does_not_alone_transfer_a_claim_about_the_visibility_of_conscience:
  fixes risen angel :: "'kind"
    and withoutMarriage explicitDisclosure :: "'kind \<Rightarrow> bool"
  assumes "withoutMarriage risen \<and> withoutMarriage angel"
    "explicitDisclosure risen \<and> \<not> explicitDisclosure angel"
  shows "(withoutMarriage risen \<and> withoutMarriage angel) \<and> \<not> (\<forall> x y. withoutMarriage x \<longrightarrow> withoutMarriage y \<longrightarrow> (explicitDisclosure x \<longleftrightarrow> explicitDisclosure y))"
  using assms by blast

lemma seeing_a_countenance_that_signifies_conscience_differs_from_observing_an_intellects_present_act_without_any_sign:
  fixes disposition :: "'kind"
    and faceShows inferred directlyObserved :: "'kind \<Rightarrow> bool"
  assumes "faceShows disposition"
    "\<forall> x. faceShows x \<longrightarrow> inferred x"
    "\<not> directlyObserved disposition"
  shows "(faceShows disposition \<and> inferred disposition) \<and> \<not> (\<forall> x. inferred x \<longrightarrow> directlyObserved x)"
  using assms by blast

lemma seeing_the_species_in_an_intellect_would_disclose_a_current_thought_only_if_possession_determined_its_present_use:
  fixes considering resting :: "'kind"
    and possesses uses :: "'kind \<Rightarrow> bool"
  assumes "possesses considering \<and> possesses resting"
    "uses considering \<and> \<not> uses resting"
  shows "considering \<noteq> resting \<and> \<not> (\<forall> k. possesses k \<longrightarrow> uses k)"
  using assms by metis

lemma greater_likeness_to_an_intellectual_object_does_not_supply_the_bodily_sign_through_which_an_image_was_detected:
  fixes image thought :: "'kind"
    and affinity :: "'kind \<Rightarrow> nat"
    and hasSign knownFromSign :: "'kind \<Rightarrow> bool"
  assumes "affinity image < affinity thought"
    "hasSign image \<and> knownFromSign image"
    "\<not> hasSign thought"
    "\<forall> x. knownFromSign x \<longrightarrow> hasSign x"
  shows "(affinity image < affinity thought \<and> \<not> knownFromSign thought) \<and> \<not> (\<forall> x y. affinity x < affinity y \<longrightarrow> knownFromSign x \<longrightarrow> knownFromSign y)"
  using assms by blast

lemma jeremiahs_claim_about_searching_the_heart_excludes_the_angels_possession_of_the_same_divine_prerogative:
  fixes angel god :: "'person"
    and searches :: "'person \<Rightarrow> bool"
  assumes "searches god"
    "\<forall> x. searches x \<longrightarrow> x = god"
    "angel \<noteq> god"
  shows "(searches god \<and> \<not> searches angel) \<and> \<not> (\<forall> x. searches x)"
  using assms by blast

lemma knowledge_of_a_disposition_from_a_sign_can_increase_when_a_subtler_observer_distinguishes_states_the_coarser_sign_does_not:
  fixes first second :: "'person"
    and coarse fine state :: "'person \<Rightarrow> 'kind"
    and readFine :: "'kind \<Rightarrow> 'kind"
  assumes "coarse first = coarse second"
    "state first \<noteq> state second"
    "readFine (fine first) = state first \<and> readFine (fine second) = state second"
  shows "(fine first \<noteq> fine second) \<and> \<not> (\<exists>decode :: 'kind \<Rightarrow> 'kind. decode (coarse first) = state first \<and> decode (coarse second) = state second)"
  using a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each[where first=first and second=second and common=coarse and proper=state] assms by metis

lemma observing_an_instance_of_knowledge_does_not_discriminate_between_the_two_mechanisms_left_open_in_augustines_reconsideration:
  fixes signAccount spiritualAccount :: "'kind"
    and explainsObservation usesBody :: "'kind \<Rightarrow> bool"
  assumes "explainsObservation signAccount \<and> explainsObservation spiritualAccount"
    "usesBody signAccount \<and> \<not> usesBody spiritualAccount"
  shows "(\<exists> m. explainsObservation m \<and> usesBody m) \<and> (\<exists> m. explainsObservation m \<and> \<not> usesBody m) \<and> \<not> (\<forall> m. explainsObservation m \<longrightarrow> usesBody m)"
  using assms by blast

lemma the_will_can_withhold_the_use_of_a_known_habit_so_that_access_to_the_habit_does_not_expose_which_thought_is_exercised:
  fixes hidden :: "'kind"
    and readNaturally signs direct :: "'kind \<Rightarrow> bool"
    and habitWhenConsidering habitWhenRefraining :: "'kind"
  assumes "habitWhenConsidering = habitWhenRefraining"
    "\<forall> x. readNaturally x \<longrightarrow> signs x \<or> direct x"
    "\<forall> x. \<not> direct x"
    "\<not> signs hidden"
  shows "habitWhenConsidering = habitWhenRefraining \<and> \<not> readNaturally hidden"
  using signs_of_thought_and_unmanifested_free_thought[where readsNaturally=readNaturally and signOf=signs and knowsWillDirectly=direct] assms by blast

lemma if_immediate_access_to_another_rational_will_requires_interior_rule_then_its_reservation_to_god_excludes_a_second_created_reader:
  fixes god observer chooser :: "'person"
    and reachesInterior knowsOtherInItself :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "observer \<noteq> god"
    "observer \<noteq> chooser"
    "\<forall> x. reachesInterior x chooser \<longrightarrow> x = god"
    "\<forall> x. x \<noteq> chooser \<longrightarrow> knowsOtherInItself x chooser \<longrightarrow> reachesInterior x chooser"
  shows "\<not> knowsOtherInItself observer chooser \<and> \<not> reachesInterior observer chooser"
  using assms by blast

lemma removal_of_bodily_opacity_can_disclose_glory_while_a_voluntarily_hidden_thought_remains_unmanifested:
  fixes first second :: "'person"
    and glory secret :: "'person \<Rightarrow> 'kind"
  assumes "glory first = glory second"
    "secret first \<noteq> secret second"
  shows "\<not> (\<exists>decode :: 'kind \<Rightarrow> 'kind. decode (glory first) = secret first \<and> decode (glory second) = secret second)"
  using a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each[where first=first and second=second and common=glory and proper=secret] assms by blast

lemma the_degree_of_generality_of_possessed_species_does_not_determine_the_object_a_knower_is_presently_considering:
  fixes left right :: "'person"
    and stock exercise :: "'person \<Rightarrow> 'kind"
  assumes "stock left = stock right"
    "exercise left \<noteq> exercise right"
  shows "\<not> (\<exists>decode :: 'kind \<Rightarrow> 'kind. decode (stock left) = exercise left \<and> decode (stock right) = exercise right)"
  using a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each[where first=left and second=right and common=stock and proper=exercise] assms by blast

lemma the_same_sensory_impression_can_be_followed_by_opposite_rational_uses_even_when_the_impression_itself_is_known:
  fixes follows resists :: "'person"
    and impression :: "'person \<Rightarrow> 'kind"
    and consents :: "'person \<Rightarrow> bool"
  assumes "impression follows = impression resists"
    "consents follows \<and> \<not> consents resists"
  shows "follows \<noteq> resists \<and> \<not> (\<exists>rule :: 'kind \<Rightarrow> bool. (\<forall> a. rule (impression a) \<longleftrightarrow> consents a))"
  using assms by metis

end
