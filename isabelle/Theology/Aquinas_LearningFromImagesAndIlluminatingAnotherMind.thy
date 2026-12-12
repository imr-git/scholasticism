theory Aquinas_LearningFromImagesAndIlluminatingAnotherMind
  imports Aquinas_EssencePowerAndTheActProperToEach
begin

lemma the_analogy_of_matter_and_maker_in_every_nature_requires_a_domain_containing_the_angel:
  fixes angel :: "'kind"
    and nature inDomain receptive productive :: "'kind \<Rightarrow> bool"
  assumes "nature angel"
    "\<forall> x. nature x \<longrightarrow> inDomain x"
    "\<forall> x. inDomain x \<longrightarrow> receptive x \<and> productive x"
  shows "(receptive angel \<and> productive angel) \<and> (\<forall> x. nature x \<longrightarrow> productive x)"
  using assms by blast

lemma an_intermediate_illuminator_is_both_receiver_and_giver_but_the_two_intellect_titles_require_converse_rules:
  fixes higher middle lower :: "'kind"
    and illuminates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and agent possible :: "'kind \<Rightarrow> bool"
  assumes "illuminates higher middle \<and> illuminates middle lower"
    "\<forall> x y. illuminates x y \<longrightarrow> agent x"
    "\<forall> x y. illuminates x y \<longrightarrow> possible y"
  shows "(possible middle \<and> agent middle) \<and> (\<exists> x y. illuminates x middle \<and> illuminates middle y)"
  using assms by blast

lemma the_two_intellectual_relations_to_a_phantasm_are_unavailable_in_a_subject_that_does_not_know_through_phantasms:
  fixes angel :: "'person"
    and image :: "'kind \<Rightarrow> bool"
    and uses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and agent possible :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. agent x \<longrightarrow> (\<exists> f. image f \<and> uses x f)"
    "\<forall> x. possible x \<longrightarrow> (\<exists> f. image f \<and> uses x f)"
    "\<forall> f. image f \<longrightarrow> \<not> uses angel f"
  shows "\<not> agent angel \<and> \<not> possible angel"
  using assms by blast

lemma a_learner_can_acquire_a_science_before_actually_considering_what_has_been_learned:
  fixes before learned attending :: "'kind"
    and possesses considers :: "'kind \<Rightarrow> bool"
  assumes "\<not> possesses before"
    "possesses learned \<and> \<not> considers learned"
    "considers attending"
    "\<forall> t. considers t \<longrightarrow> possesses t"
  shows "(before \<noteq> learned \<and> learned \<noteq> attending \<and> before \<noteq> attending) \<and> \<not> (\<forall> t. possesses t \<longrightarrow> considers t)"
  using assms by metis

lemma a_natural_angelic_object_already_intelligible_and_a_naturally_possessed_form_remove_two_distinct_needs:
  fixes angel human :: "'kind"
    and abstraction reception potentialObjects lacksForms :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. abstraction x \<longrightarrow> potentialObjects x"
    "\<forall> x. reception x \<longrightarrow> lacksForms x"
    "\<not> potentialObjects angel \<and> \<not> lacksForms angel"
    "abstraction human \<and> reception human"
  shows "(\<not> abstraction angel \<and> \<not> reception angel) \<and> (potentialObjects human \<and> lacksForms human) \<and> angel \<noteq> human"
  using the_human_distinction_of_agent_and_possible_intellect[where angel=angel and needsAbstraction=abstraction and needsReception=reception and objectsMerelyPotential=potentialObjects and naturallyLacksSpecies=lacksForms] assms by metis

lemma an_actually_possessed_natural_knowledge_has_no_prior_stage_of_its_absence_from_the_knower:
  fixes existsAt possesses :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. existsAt t \<longrightarrow> possesses t"
  shows "\<not> (\<exists> s t. existsAt s \<and> existsAt t \<and> \<not> possesses s \<and> possesses t)"
  using assms by blast

lemma communicating_an_already_intelligible_teaching_to_another_mind_does_not_make_the_teaching_newly_intelligible_in_itself:
  fixes higher lower :: "'person"
    and teaching :: "'kind"
    and distinguishes canUnderstand :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and adaptedTo receives :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and alreadyIntelligible merelyPotential :: "'kind \<Rightarrow> bool"
  assumes "distinguishes higher teaching"
    "\<forall> f. distinguishes higher f \<longrightarrow> adaptedTo f lower"
    "receives teaching lower"
    "\<forall> f x. adaptedTo f x \<longrightarrow> receives f x \<longrightarrow> canUnderstand x f"
    "alreadyIntelligible teaching"
    "\<forall> f. alreadyIntelligible f \<longrightarrow> \<not> merelyPotential f"
  shows "(canUnderstand lower teaching \<and> \<not> merelyPotential teaching) \<and> \<not> (\<forall> f. canUnderstand lower f \<longrightarrow> merelyPotential f)"
  using illumination_adapts_a_universal_truth_to_a_lesser_recipient[where higher=higher and lower=lower and teaching=teaching and distinguishes=distinguishes and adaptedTo=adaptedTo and receives=receives and canUnderstand=canUnderstand] assms by blast

lemma reception_of_a_revealed_mystery_does_not_supply_an_example_of_acquiring_a_naturally_knowable_form:
  fixes angel :: "'person"
    and mystery :: "'kind"
    and naturallyKnown disclosed knownByGrace acquiredNaturally :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> naturallyKnown angel mystery"
    "disclosed angel mystery"
    "\<forall> a f. disclosed a f \<longrightarrow> knownByGrace a f"
    "\<forall> a f. acquiredNaturally a f \<longrightarrow> naturallyKnown a f"
  shows "(knownByGrace angel mystery \<and> \<not> acquiredNaturally angel mystery) \<and> \<not> (\<forall> f. disclosed angel f \<longrightarrow> acquiredNaturally angel f)"
  using graced_disclosure_of_hidden_mysteries[where angel=angel and mystery=mystery and naturallyKnown=naturallyKnown and disclosed=disclosed and knownByGrace=knownByGrace] assms by blast

end
