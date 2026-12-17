theory Teaching_Before_Profession_And_The_Meaning_Of_Preparation
  imports The_Profession_Of_Abraham_And_The_Interpretation_Of_Its_Sign
begin

lemma the_argument_from_life_before_learning_identifies_natural_life_with_the_life_given_in_baptism:
  fixes beforehand :: "'t"
    and canLearn living baptized :: "'t \<Rightarrow> bool"
  assumes "\<not> baptized beforehand"
    "\<forall> t. canLearn t \<longrightarrow> living t"
    "\<forall> t. living t \<longrightarrow> baptized t"
  shows "\<not> canLearn beforehand"
  using assms by blast

lemma a_person_can_be_naturally_alive_and_teachable_before_receiving_spiritual_regeneration:
  fixes adult :: "'p"
    and rational capable regenerated :: "'p \<Rightarrow> bool"
  assumes "rational adult"
    "\<forall> p. rational p \<longrightarrow> capable p"
    "\<not> regenerated adult"
  shows "capable adult \<and> \<not> (\<forall> p. capable p \<longrightarrow> regenerated p)"
  using assms by blast

lemma the_infants_inability_to_learn_personally_excludes_catechesis_only_if_every_presentation_requires_personal_instruction:
  fixes child :: "'p"
    and understands presented :: "'p \<Rightarrow> bool"
  assumes "\<not> understands child"
    "\<forall> p. presented p \<longrightarrow> understands p"
  shows "\<not> presented child"
  using assms by blast

lemma the_churchs_representative_profession_for_an_infant_allows_the_corresponding_instruction_to_be_heard_by_others:
  fixes child :: "'p"
    and sign calledFaithful personalAct :: "'p \<Rightarrow> bool"
  assumes "sign child"
    "\<not> personalAct child"
    "\<forall> p. sign p \<longrightarrow> calledFaithful p"
  shows "calledFaithful child \<and> \<not> (\<forall> p. calledFaithful p \<longrightarrow> personalAct p)"
  by (rule the_churchs_profession_can_ground_the_childs_sacramental_designation_while_the_child_is_unable_to_profess[where child=child and sign=sign and calledFaithful=calledFaithful and personallyBelieves=personalAct, OF assms(1-3)])

lemma lack_of_knowledge_of_future_faith_blocks_a_prediction_but_reaches_a_profession_only_if_it_is_such_a_prediction:
  fixes child :: "'p"
    and knownFuture warrantedPrediction profession :: "'p \<Rightarrow> bool"
  assumes "\<not> knownFuture child"
    "\<forall> p. warrantedPrediction p \<longrightarrow> knownFuture p"
    "\<forall> p. profession p \<longrightarrow> warrantedPrediction p"
  shows "\<not> warrantedPrediction child \<and> \<not> profession child"
  using assms by blast

lemma the_sponsors_profession_and_undertaking_of_care_can_be_true_without_a_guarantee_of_adult_assent:
  fixes child sponsor :: "'p"
    and answers cares diligent owes breaches answerable :: "'p \<Rightarrow> bool"
  assumes "answers sponsor"
    "\<forall> p. answers p \<longrightarrow> cares p"
    "diligent sponsor"
    "\<forall> p. answers p \<longrightarrow> diligent p \<longrightarrow> \<not> answerable p"
    "owes child"
    "breaches child"
    "\<forall> p. owes p \<longrightarrow> breaches p \<longrightarrow> answerable p"
  shows "(cares sponsor \<and> \<not> answerable sponsor) \<and> answerable child \<and> sponsor \<noteq> child \<and> \<not> (\<forall> p. cares p \<longrightarrow> answerable p)"
  by (rule the_sponsors_suretyship_entails_a_real_obligation_of_care_without_making_the_diligent_sponsor_liable_for_every_later_breach[where child=child and sponsor=sponsor and answersFor=answers and mustCare=cares and diligent=diligent and owesPledge=owes and breaches=breaches and answerable=answerable, OF assms(1-7)])

lemma rabanuss_precedence_of_instruction_allows_the_adult_to_know_the_obligation_assumed_while_leaving_necessity_cases_open:
  fixes ordinary urgent :: "'c"
    and taught understands valid :: "'c \<Rightarrow> bool"
  assumes "taught ordinary"
    "\<forall> c. taught c \<longrightarrow> understands c"
    "valid urgent"
    "\<not> taught urgent"
  shows "(taught ordinary \<and> understands ordinary) \<and> (valid urgent \<and> \<not> taught urgent) \<and> \<not> (\<forall> c. valid c \<longrightarrow> taught c)"
  by (rule prebaptismal_instruction_can_make_the_professed_obligation_known_without_being_a_condition_of_every_valid_baptism[where ordinary=ordinary and exception=urgent and instructed=taught and understandsObligation=understands and valid=valid, OF assms(1-4)])

lemma a_rule_limited_to_those_experiencing_bodily_affliction_would_fail_to_cover_every_candidate:
  fixes candidate :: "'p"
    and bodilyAfflicted candidateForRite :: "'p \<Rightarrow> bool"
  assumes "\<not> bodilyAfflicted candidate"
    "\<forall> p. candidateForRite p \<longrightarrow> bodilyAfflicted p"
  shows "\<not> candidateForRite candidate"
  using assms by blast

lemma a_common_spiritual_condition_need_not_be_manifest_in_a_bodily_affliction_in_every_candidate:
  fixes candidate :: "'p"
    and inherited bodily :: "'p \<Rightarrow> bool"
  assumes "inherited candidate"
    "\<not> bodily candidate"
  shows "inherited candidate \<and> \<not> (\<forall> p. inherited p \<longrightarrow> bodily p)"
  using assms by blast

lemma the_priority_objection_takes_removal_of_the_obstacle_to_require_prior_remission_of_sin:
  fixes before :: "'t"
    and removed pardoned :: "'t \<Rightarrow> bool"
  assumes "\<not> pardoned before"
    "\<forall> t. removed t \<longrightarrow> pardoned t"
  shows "\<not> removed before"
  using assms by blast

lemma removing_an_obstacle_to_receiving_the_rite_and_removing_a_bar_to_glory_have_distinct_objects:
  fixes before after :: "'t"
    and ready debt :: "'t \<Rightarrow> bool"
  assumes "ready before \<and> debt before"
    "\<not> debt after"
  shows "(ready before \<and> debt before) \<and> before \<noteq> after \<and> \<not> (\<forall> t. ready t \<longrightarrow> \<not> debt t)"
  using assms by metis

lemma one_practice_directed_against_an_adverse_power_excludes_another_only_on_an_exhaustive_account_of_its_office:
  fixes first other :: "'r"
    and meetsAll distinctOffice :: "'r \<Rightarrow> bool"
  assumes "meetsAll first"
    "\<forall> r. meetsAll r \<longrightarrow> \<not> distinctOffice other"
  shows "\<not> distinctOffice other"
  using assms by blast

lemma once_only_preparation_and_a_later_repeatable_remedy_can_serve_distinct_occasions:
  fixes baptismal later :: "'r"
    and repeatable :: "'r \<Rightarrow> bool"
  assumes "\<not> repeatable baptismal"
    "repeatable later"
  shows "baptismal \<noteq> later"
  using assms by metis

lemma the_preparation_named_in_the_canonical_witness_is_assigned_to_the_benefit_of_both_children_and_older_candidates:
  fixes child adversary :: "'p"
    and rite :: "'r"
    and benefits targets :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
    and createdGood :: "'p \<Rightarrow> bool"
  assumes "createdGood child"
    "benefits rite child"
    "targets rite adversary"
    "\<not> targets rite child"
  shows "(createdGood child \<and> benefits rite child \<and> \<not> targets rite child) \<and> (targets rite adversary \<and> child \<noteq> adversary) \<and> \<not> (\<forall> p. benefits rite p \<longrightarrow> targets rite p)"
  by (rule the_child_benefiting_from_exorcism_is_distinct_from_the_adversarial_power_against_which_it_is_directed[where child=child and adversary=adversary and rite=rite and benefits=benefits and targets=targets and createdGood=createdGood, OF assms(1-4)])

end
