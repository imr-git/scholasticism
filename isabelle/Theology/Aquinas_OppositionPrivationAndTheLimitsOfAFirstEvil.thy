theory Aquinas_OppositionPrivationAndTheLimitsOfAFirstEvil
  imports Aquinas_ProvidenceAndTheDifferentRespectsInACalamity
begin

lemma opposed_effects_imply_opposed_local_causes_under_the_objectors_rule_but_leave_their_common_source_open:
  fixes life death source :: "'kind"
    and localCause :: "'kind \<Rightarrow> 'kind"
    and opposed supplies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "opposed life death"
    "\<forall> x y. opposed x y \<longrightarrow> opposed (localCause x) (localCause y)"
    "supplies source (localCause life) \<and> supplies source (localCause death)"
  shows "opposed (localCause life) (localCause death) \<and> (\<exists> z. supplies z (localCause life) \<and> supplies z (localCause death))"
  using assms by blast

lemma aristotles_conditional_about_natural_contraries_requires_the_proposed_supreme_opposites_to_form_such_a_pair:
  fixes high low :: "'kind"
    and occurs :: "'kind \<Rightarrow> bool"
    and pair sharesMatter :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "occurs high"
    "\<forall> x y. occurs x \<longrightarrow> pair x y \<longrightarrow> sharesMatter x y \<longrightarrow> occurs y"
  shows "(pair high low \<and> sharesMatter high low) \<longrightarrow> occurs low"
  using assms by blast

lemma the_existence_of_ordered_degrees_does_not_supply_a_worst_degree_even_with_a_minimum:
  shows "(\<forall>n::nat. 0 \<le> n) \<and> \<not> (\<exists>highest::nat. \<forall>n::nat. n \<le> highest)"
  by (metis Suc_n_not_le_n le0)

lemma reducing_participants_to_a_source_by_essence_requires_that_the_predicate_is_positively_participated:
  fixes bearer quality :: "'kind"
    and participates essentially :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "participates bearer quality"
    "\<forall> x q. participates x q \<longrightarrow> (\<exists> s. essentially s q)"
  shows "(\<exists> s. essentially s quality) \<and> \<not> (\<forall> x. \<not> essentially x quality)"
  using assms by blast

lemma reducing_incidental_causation_to_direct_causation_of_the_very_same_loss_is_an_extra_condition:
  fixes goodAgent loss :: "'kind"
    and incidental direct :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "incidental goodAgent loss"
    "\<forall> x y. incidental x y \<longrightarrow> (\<exists> z. direct z y)"
  shows "(\<exists> z. direct z loss) \<and> \<not> (\<forall> z. \<not> direct z loss)"
  using assms by blast

lemma two_finite_explanatory_chains_can_have_distinct_terminal_sources:
  fixes first second leftLoss rightLoss :: "'kind"
    and cause :: "'kind \<Rightarrow> 'kind"
  assumes "cause leftLoss = first"
    "cause rightLoss = second"
    "first \<noteq> second"
  shows "(cause leftLoss \<noteq> cause rightLoss) \<and> \<not> (\<exists> x. cause leftLoss = x \<and> cause rightLoss = x)"
  using assms by metis

lemma a_supposed_independent_evil_first_principle_would_itself_fall_within_the_range_of_the_universal_cause_of_being:
  fixes god :: "'kind"
    and existsAs rival :: "'kind \<Rightarrow> bool"
    and fromSource :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. existsAs x \<longrightarrow> x \<noteq> god \<longrightarrow> fromSource x god"
    "\<forall> x. rival x \<longrightarrow> existsAs x \<and> x \<noteq> god"
    "\<forall> x. rival x \<longrightarrow> \<not> fromSource x god"
  shows "\<not> (\<exists> x. rival x)"
  using assms by blast

lemma a_principle_that_was_evil_in_every_respect_would_need_being_and_thereby_lose_its_defining_condition:
  fixes being good utterlyEvil first :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. first x \<longrightarrow> being x"
    "\<forall> x. being x \<longrightarrow> good x"
    "\<forall> x. utterlyEvil x \<longrightarrow> \<not> good x"
  shows "(\<not> (\<exists> x. first x \<and> utterlyEvil x)) \<and> (\<forall> x. first x \<longrightarrow> good x)"
  using no_first_evil_by_essence[where isBeing=being and firstEvil="\<lambda>x. first x \<and> utterlyEvil x" and good=good] assms by blast

lemma complete_destruction_of_the_subject_would_remove_the_privative_evil_along_with_every_remaining_good:
  fixes bearer :: "'person"
    and finalStage :: "'kind"
    and existsAt corruptAt goodAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> goodAt bearer finalStage"
    "\<forall> p t. existsAt p t \<longrightarrow> goodAt p t"
    "\<forall> p t. corruptAt p t \<longrightarrow> existsAt p t"
  shows "\<not> existsAt bearer finalStage \<and> \<not> corruptAt bearer finalStage"
  using once_the_subject_of_corruption_is_wholly_gone_there_is_no_remaining_corruption_of_that_subject[where creature=bearer and last=finalStage and existsAt=existsAt and corruptAt=corruptAt] assms by blast

lemma aristotles_case_of_anger_in_every_respect_and_aquinass_metaphysical_limit_require_different_premises:
  fixes person :: "'person"
    and wrongPerson wrongOccasion quick excessive prolonged tolerable :: "'person \<Rightarrow> bool"
  assumes "(wrongPerson person \<and> wrongOccasion person) \<and> (quick person \<and> excessive person)"
    "\<forall> p. wrongPerson p \<longrightarrow> wrongOccasion p \<longrightarrow> quick p \<longrightarrow> excessive p \<longrightarrow> prolonged p \<longrightarrow> \<not> tolerable p"
    "tolerable person"
  shows "(quick person \<and> excessive person) \<and> \<not> prolonged person"
  using assms by blast

lemma the_explanation_of_an_incidental_privative_effect_depends_on_a_direct_explanation_and_cannot_be_first_under_that_description:
  fixes incidental :: "'kind \<Rightarrow> bool"
    and direct :: "'kind \<Rightarrow> bool"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and first :: "'kind \<Rightarrow> bool"
  assumes "\<forall> i. incidental i \<longrightarrow> (\<exists> d. direct d \<and> prior d i)"
    "\<forall> i. first i \<longrightarrow> \<not> (\<exists> d. prior d i)"
  shows "\<forall> i. incidental i \<longrightarrow> ((\<exists> d. direct d \<and> prior d i) \<and> \<not> first i)"
  using assms by blast

lemma the_fire_that_burns_a_poor_persons_house_can_have_an_ordered_nature_and_cause_a_genuine_particular_harm:
  fixes fire dwelling :: "'kind"
    and harms :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and naturalGood ordered intrinsicallyEvil :: "'kind \<Rightarrow> bool"
  assumes "harms fire dwelling"
    "ordered fire \<and> naturalGood fire"
    "\<forall> x. naturalGood x \<longrightarrow> \<not> intrinsicallyEvil x"
  shows "(harms fire dwelling \<and> ordered fire) \<and> \<not> (\<forall> x y. harms x y \<longrightarrow> intrinsicallyEvil x)"
  using assms by blast

lemma a_supposed_first_evil_would_have_at_least_one_good_measure_if_it_were_a_positive_nature:
  fixes candidate :: "'person"
    and actual bodily incorporeal whollyEvil :: "'person \<Rightarrow> bool"
    and sensibleForm intelligibleForm measure goodIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actual candidate"
    "\<forall> x. actual x \<longrightarrow> bodily x \<or> incorporeal x"
    "\<forall> x. bodily x \<longrightarrow> (\<exists> f. sensibleForm x f)"
    "\<forall> x. incorporeal x \<longrightarrow> (\<exists> f. intelligibleForm x f)"
    "\<forall> x f. sensibleForm x f \<or> intelligibleForm x f \<longrightarrow> (\<exists> m. measure x m)"
    "\<forall> x m. measure x m \<longrightarrow> goodIn x m"
    "\<forall> x. whollyEvil x \<longrightarrow> (\<forall> m. \<not> goodIn x m)"
  shows "(\<exists> m. goodIn candidate m) \<and> \<not> whollyEvil candidate"
  using a_supposed_highest_evil_cannot_be_a_bodily_or_an_incorporeal_positive_nature[where actual=actual and bodily=bodily and incorporeal=incorporeal and whollyEvil=whollyEvil and sensibleForm=sensibleForm and intelligibleForm=intelligibleForm and measure=measure and goodIn=goodIn] assms by blast

lemma different_local_causes_of_contrary_effects_can_both_depend_on_the_same_cause_of_their_being:
  fixes god heating cooling :: "'kind"
    and opposed supplies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and hasBeing :: "'kind \<Rightarrow> bool"
  assumes "opposed heating cooling"
    "hasBeing heating \<and> hasBeing cooling"
    "\<forall> x. hasBeing x \<longrightarrow> supplies god x"
  shows "(opposed heating cooling \<and> (supplies god heating \<and> supplies god cooling)) \<and> \<not> (\<forall> x y. opposed x y \<longrightarrow> \<not> (\<exists> z. supplies z x \<and> supplies z y))"
  using assms by blast

lemma the_good_that_can_undergo_privation_has_a_capacity_that_the_supreme_good_as_pure_act_excludes:
  fixes god patient :: "'kind"
    and potent admitsLoss :: "'kind \<Rightarrow> bool"
  assumes "\<not> potent god"
    "admitsLoss patient"
    "\<forall> x. admitsLoss x \<longrightarrow> potent x"
  shows "(potent patient \<and> \<not> admitsLoss god) \<and> patient \<noteq> god"
  using assms by metis

lemma greater_privation_can_be_measured_by_distance_from_a_single_good_term_without_approaching_an_existing_worst_thing:
  shows "(\<forall>n::nat. n < n+1) \<and> ((\<forall>n::nat. 0 \<le> n) \<and> \<not> (\<exists>worst::nat. \<forall>n::nat. n \<le> worst))"
  using the_existence_of_ordered_degrees_does_not_supply_a_worst_degree_even_with_a_minimum by auto

lemma the_loss_of_participation_in_a_good_does_not_provide_a_participation_in_a_positive_evil:
  fixes bearer dueGood :: "'kind"
    and due participates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and positiveGood evilEssence :: "'kind \<Rightarrow> bool"
  assumes "due bearer dueGood \<and> \<not> participates bearer dueGood"
    "\<forall> x q. participates x q \<longrightarrow> positiveGood q"
    "\<forall> q. evilEssence q \<longrightarrow> \<not> positiveGood q"
  shows "(due bearer dueGood \<and> \<not> participates bearer dueGood) \<and> \<not> (\<exists> q. participates bearer q \<and> evilEssence q)"
  using assms by blast

lemma a_majority_within_a_restricted_population_need_not_be_a_majority_of_the_whole:
  fixes faults soundHuman otherSound :: "nat"
  assumes "soundHuman < faults"
    "faults < otherSound"
  shows "(soundHuman < faults \<and> faults < soundHuman + otherSound) \<and> \<not> (otherSound + soundHuman \<le> faults)"
  using assms by linarith

lemma ending_a_regress_at_a_good_agent_with_an_incidental_loss_does_not_require_an_evil_agent_before_that_action:
  fixes agent form loss :: "'kind"
    and good :: "'kind \<Rightarrow> bool"
    and induces aims entails :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "good agent"
    "induces agent form \<and> aims agent form"
    "entails form loss"
    "\<forall> x. \<not> aims x loss"
  shows "(good agent \<and> (\<exists> x f. induces x f \<and> (aims x f \<and> entails f loss))) \<and> \<not> (\<exists> x. aims x loss)"
  using an_intended_effect_entailing_a_loss_supplies_an_incidental_explanation_even_when_no_agent_aims_at_that_loss[where agent=agent and form=form and loss=loss and induces=induces and aims=aims and entails=entails] assms by blast

end
