theory Aquinas_ThreeSensesOfPassivityAndTheReceptivityOfHumanUnderstanding
  imports Aquinas_TheIntellectAsAPowerAndTheWholeSoulNamedFromItsHighestPower
begin

lemma requiring_matter_for_every_instance_of_being_affected_would_exclude_an_immaterial_intellect_but_also_its_reception_of_truth:
  fixes intellect :: "'kind"
    and material receptive learns :: "'kind \<Rightarrow> bool"
  assumes "\<not> material intellect"
    "\<forall> x. receptive x \<longrightarrow> material x"
    "\<forall> x. learns x \<longrightarrow> receptive x"
  shows "\<not> receptive intellect \<and> \<not> learns intellect"
  using assms by blast

lemma aristotles_corruptible_passive_intellect_would_exclude_immortal_receptivity_if_both_uses_of_passive_had_identical_extension:
  fixes faculty :: "'kind"
    and perishes namedPassive receptive :: "'kind \<Rightarrow> bool"
  assumes "\<not> perishes faculty"
    "\<forall> x. namedPassive x \<longrightarrow> perishes x"
    "\<forall> x. receptive x \<longrightarrow> namedPassive x"
  shows "\<not> namedPassive faculty \<and> \<not> receptive faculty"
  using assms by blast

lemma the_higher_rank_of_intellect_would_make_all_its_powers_active_only_if_activity_were_preserved_across_different_objects:
  fixes nutrition intellect :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and active :: "'kind \<Rightarrow> bool"
  assumes "rank nutrition < rank intellect"
    "active nutrition"
    "\<forall> x y. rank x < rank y \<longrightarrow> active x \<longrightarrow> active y"
  shows "active intellect \<and> nutrition \<noteq> intellect"
  using assms by (metis less_irrefl)

lemma augustines_causal_maxim_excludes_making_spirit_the_passive_material_out_of_which_a_bodily_agent_fashions_its_likeness:
  fixes body spirit :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and formsAsMatter :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "rank body < rank spirit"
    "\<forall> x y. formsAsMatter x y \<longrightarrow> rank y < rank x"
  shows "(\<not> formsAsMatter body spirit \<and> body \<noteq> spirit) \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> formsAsMatter x y)"
  using assms by (metis less_asym less_irrefl)

lemma aristotles_analogy_between_thinking_and_sensation_calls_for_reception_of_form_while_preserving_the_faculty:
  fixes learning :: "'kind"
    and receives persists destroyed :: "'kind \<Rightarrow> bool"
  assumes "receives learning"
    "persists learning"
    "\<forall> e. persists e \<longrightarrow> \<not> destroyed e"
  shows "(receives learning \<and> \<not> destroyed learning) \<and> \<not> (\<forall> e. receives e \<longrightarrow> destroyed e)"
  using assms by blast

lemma illness_health_and_learning_separate_harmful_loss_any_replacement_and_actualization_without_loss:
  fixes illness healing learning :: "'kind"
    and harmful replaces actualizes :: "'kind \<Rightarrow> bool"
  assumes "harmful illness \<and> replaces illness"
    "\<not> harmful healing \<and> replaces healing"
    "actualizes learning \<and> \<not> replaces learning"
  shows "(illness \<noteq> healing \<and> healing \<noteq> learning \<and> illness \<noteq> learning) \<and> \<not> (\<forall> e. replaces e \<longrightarrow> harmful e) \<and> \<not> (\<forall> e. actualizes e \<longrightarrow> replaces e)"
  using assms by metis

lemma a_finite_intellect_cannot_be_the_underived_actuality_of_the_whole_range_to_which_knowledge_extends:
  fixes god creature :: "'kind"
    and infinite original receptive :: "'kind \<Rightarrow> bool"
  assumes "original god"
    "\<forall> x. original x \<longrightarrow> infinite x"
    "\<not> infinite creature"
    "\<forall> x. original x \<or> receptive x"
  shows "(infinite god \<and> \<not> original creature \<and> receptive creature) \<and> god \<noteq> creature"
  using assms by metis

lemma an_angels_connatural_possession_is_compatible_with_later_disclosure_while_the_human_acquires_initially_unpossessed_knowledge:
  fixes early late :: "'kind"
    and existsAt naturalForm mystery humanKnows :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. existsAt t \<longrightarrow> naturalForm t"
    "existsAt early \<and> \<not> mystery early"
    "existsAt late \<and> mystery late"
    "\<not> humanKnows early \<and> humanKnows late"
  shows "(naturalForm early \<and> naturalForm late \<and> \<not> mystery early \<and> mystery late) \<and> (early \<noteq> late \<and> \<not> (\<forall> t. naturalForm t \<longrightarrow> humanKnows t))"
  proof -
  have h: "(naturalForm early \<and> \<not> mystery early) \<and> (naturalForm late \<and> mystery late)" using a_connaturally_possessed_form_precludes_an_initial_lack_while_later_disclosure_can_supply_a_previously_unknown_mystery[where early=early and later=late and existsAt=existsAt and naturalForm=naturalForm and knowsMystery=mystery] assms by blast
  show ?thesis using h assms by metis
qed

lemma a_learner_can_be_receptive_without_having_the_matter_required_for_losing_a_form:
  fixes learner :: "'person"
    and truth :: "'kind"
    and initial actual receives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and receptive material :: "'person \<Rightarrow> bool"
  assumes "initial learner truth"
    "actual learner truth"
    "\<forall> x f. initial x f \<longrightarrow> actual x f \<longrightarrow> receives x f"
    "\<forall> x f. receives x f \<longrightarrow> receptive x"
    "\<not> material learner"
  shows "(receptive learner \<and> \<not> material learner) \<and> \<not> (\<forall> x. receptive x \<longrightarrow> material x)"
  proof -
  have h: "receptive learner" using learning_instantiates_reception_in_the_broad_sense[where learner=learner and truth=truth and initiallyPotential=initial and laterActual=actual and receives=receives and receptive=receptive] assms by blast
  show ?thesis using h assms by blast
qed

lemma either_proposed_organic_referent_of_passive_intellect_differs_from_the_incorruptible_receptivity_of_the_possible_intellect:
  fixes appetite cogitative possible designation :: "'kind"
    and organic perishable receptive :: "'kind \<Rightarrow> bool"
  assumes "designation = appetite \<or> designation = cogitative"
    "organic appetite \<and> organic cogitative"
    "\<forall> x. organic x \<longrightarrow> perishable x"
    "receptive possible \<and> \<not> perishable possible"
  shows "(perishable designation \<and> designation \<noteq> possible) \<and> \<not> (\<forall> x. receptive x \<longrightarrow> perishable x)"
  using assms by metis

lemma an_agent_can_rank_above_its_own_patient_while_a_receptive_intellect_ranks_above_the_vegetative_agent_of_another_effect:
  fixes vegetative body intellect :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and active receptive :: "'kind \<Rightarrow> bool"
  assumes "active vegetative"
    "receptive body \<and> rank body < rank vegetative"
    "receptive intellect \<and> rank vegetative < rank intellect"
  shows "(rank body < rank intellect \<and> rank vegetative < rank intellect) \<and> \<not> (\<forall> x y. active x \<longrightarrow> receptive y \<longrightarrow> rank y \<le> rank x)"
  using assms by (metis less_trans not_le)

end
