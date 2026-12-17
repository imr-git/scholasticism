theory The_Opposites_Of_Virtue_And_The_Senses_Of_Nature
  imports Moral_Vice
begin

lemma uniqueness_of_the_contrary_excludes_vice_only_if_vice_and_sin_oppose_virtue_in_the_same_respect:
  fixes vice sin :: "'d"
    and opposite :: "'d \<Rightarrow> bool"
  assumes "opposite sin"
    "vice \<noteq> sin"
    "\<forall> x y. opposite x \<longrightarrow> opposite y \<longrightarrow> x = y"
  shows "\<not> opposite vice"
  using assms by blast

lemma the_uniqueness_of_a_contrary_in_one_respect_does_not_identify_opposites_in_distinct_respects:
  fixes vice malice sin :: "'d"
    and disposition goodness operation :: "'r"
    and opposing :: "'d \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "opposing vice disposition \<and> opposing malice goodness \<and> opposing sin operation"
    "vice \<noteq> sin"
    "\<forall> x y r. opposing x r \<longrightarrow> opposing y r \<longrightarrow> x = y"
  shows "(opposing malice goodness \<and> opposing sin operation) \<and> disposition \<noteq> operation"
  using assms by metis

lemma the_language_of_a_perfected_power_would_exclude_vice_only_if_every_opposite_had_to_name_the_power_itself:
  fixes vice :: "'d"
    and namesPower opposesVirtue :: "'d \<Rightarrow> bool"
  assumes "\<not> namesPower vice"
    "\<forall> d. opposesVirtue d \<longrightarrow> namesPower d"
  shows "\<not> opposesVirtue vice"
  using assms by blast

lemma because_operation_depends_on_actual_disposition_a_defect_of_the_bearer_can_obstruct_the_capacity_for_good_operation:
  fixes bearer :: "'h"
    and wellDisposed ableToProduceGood defective :: "'h \<Rightarrow> bool"
  assumes "defective bearer"
    "\<forall> h. defective h \<longrightarrow> \<not> wellDisposed h"
    "\<forall> h. ableToProduceGood h \<longrightarrow> wellDisposed h"
  shows "\<not> wellDisposed bearer \<and> \<not> ableToProduceGood bearer"
  using assms by blast

lemma identifying_virtue_with_health_and_taking_disease_as_its_unique_opposite_would_replace_vice_with_disease:
  fixes disease vice :: "'d"
    and oppositeHealth oppositeVirtue :: "'d \<Rightarrow> bool"
  assumes "oppositeHealth disease"
    "\<forall> x. oppositeVirtue x \<longrightarrow> oppositeHealth x"
    "\<forall> x y. oppositeHealth x \<longrightarrow> oppositeHealth y \<longrightarrow> x = y"
    "vice \<noteq> disease"
  shows "\<not> oppositeVirtue vice"
  using assms by blast

lemma a_disordered_affection_without_the_condition_called_disease_makes_viciousness_a_wider_description:
  fixes passionCase :: "'h"
    and vicious diseased ill :: "'h \<Rightarrow> bool"
  assumes "vicious passionCase \<and> \<not> diseased passionCase"
    "\<forall> h. ill h \<longrightarrow> diseased h"
  shows "(vicious passionCase \<and> \<not> ill passionCase) \<and> \<not> (\<forall> h. vicious h \<longrightarrow> diseased h)"
  using assms by blast

lemma the_avaricious_person_who_is_not_presently_stealing_exemplifies_a_bad_quality_without_its_corresponding_act:
  fixes miser :: "'p"
    and avaricious presentlyStealing badlyDisposed :: "'p \<Rightarrow> bool"
  assumes "avaricious miser \<and> \<not> presentlyStealing miser"
    "\<forall> p. avaricious p \<longrightarrow> badlyDisposed p"
  shows "(badlyDisposed miser \<and> \<not> presentlyStealing miser) \<and> \<not> (\<forall> p. badlyDisposed p \<longrightarrow> presentlyStealing p)"
  using assms by blast

lemma the_constitutive_opposition_of_vice_to_virtue_is_explained_by_their_incompatible_relations_to_due_disposition:
  fixes disposition :: "'h"
    and virtuous due vicious :: "'h \<Rightarrow> bool"
  assumes "vicious disposition"
    "\<forall> h. vicious h \<longrightarrow> \<not> due h"
    "\<forall> h. virtuous h \<longrightarrow> due h"
  shows "\<not> due disposition \<and> \<not> virtuous disposition"
proof -
  note contrary = vice_opposes_the_constitution_of_virtue[where h=disposition and virtue=virtuous and dueDisposition=due and vice=vicious, OF assms]
  from contrary assms(1,2) show ?thesis by blast
qed

lemma a_virtues_acquisition_by_training_or_infusion_undermines_an_argument_that_takes_nature_only_as_origin:
  fixes habit :: "'d"
    and oppositeInnate contraryToNature :: "'d \<Rightarrow> bool"
  assumes "\<not> oppositeInnate habit"
    "\<forall> d. contraryToNature d \<longrightarrow> oppositeInnate d"
  shows "\<not> contraryToNature habit"
  using assms by blast

lemma an_acquired_disposition_can_direct_a_person_toward_what_fits_nature_without_itself_being_innate:
  fixes trained :: "'h"
    and innate ordersToReason accordsWithNature :: "'h \<Rightarrow> bool"
  assumes "\<not> innate trained \<and> ordersToReason trained"
    "\<forall> h. ordersToReason h \<longrightarrow> accordsWithNature h"
  shows "(accordsWithNature trained \<and> \<not> innate trained) \<and> \<not> (\<forall> h. accordsWithNature h \<longrightarrow> innate h)"
  using assms by blast

lemma the_stone_that_cannot_be_trained_to_rise_supplies_a_premise_about_native_tendency_applied_to_a_learned_vice:
  fixes vice :: "'d"
    and learned contraryToNature :: "'d \<Rightarrow> bool"
  assumes "learned vice"
    "\<forall> d. contraryToNature d \<longrightarrow> \<not> learned d"
  shows "\<not> contraryToNature vice"
  using assms by blast

lemma being_opposed_to_the_norm_of_rational_nature_and_being_excluded_by_a_native_tendency_have_different_extensions:
  fixes vice :: "'h"
    and learned againstRationalNorm prohibitedByTendency :: "'h \<Rightarrow> bool"
  assumes "learned vice \<and> againstRationalNorm vice"
    "\<forall> h. prohibitedByTendency h \<longrightarrow> \<not> learned h"
  shows "(againstRationalNorm vice \<and> \<not> prohibitedByTendency vice) \<and> \<not> (\<forall> h. againstRationalNorm h \<longrightarrow> prohibitedByTendency h)"
  using assms by blast

lemma taking_frequency_as_the_measure_of_nature_would_make_a_widespread_fault_natural:
  fixes vice :: "'d"
    and frequent againstNature :: "'d \<Rightarrow> bool"
  assumes "frequent vice"
    "\<forall> d. againstNature d \<longrightarrow> \<not> frequent d"
  shows "\<not> againstNature vice"
  using assms by blast

lemma the_frequency_of_sensible_attraction_does_not_make_its_opposition_to_reason_a_rational_perfection:
  fixes disordered innocent :: "'a"
    and followsSense opposesReason vicious :: "'a \<Rightarrow> bool"
  assumes "followsSense disordered \<and> opposesReason disordered \<and> followsSense innocent \<and> \<not> opposesReason innocent"
    "\<forall> a. followsSense a \<longrightarrow> (vicious a \<longleftrightarrow> opposesReason a)"
  shows "(vicious disordered \<and> \<not> vicious innocent) \<and> \<not> (\<forall> a. followsSense a \<longrightarrow> vicious a)"
  using assms by blast

lemma augustines_definition_against_eternal_law_would_displace_the_natural_standard_only_if_the_superior_law_excluded_it:
  fixes fault :: "'a"
    and againstLaw againstNature :: "'a \<Rightarrow> bool"
  assumes "againstLaw fault"
    "\<forall> a. againstLaw a \<longrightarrow> \<not> againstNature a"
  shows "\<not> againstNature fault"
  using assms by blast

lemma a_deviation_from_the_derived_rational_order_can_also_be_a_deviation_from_the_art_that_establishes_it:
  fixes fault :: "'a"
    and againstReason contraryToExemplar againstLaw :: "'a \<Rightarrow> bool"
  assumes "againstReason fault"
    "\<forall> a. againstReason a \<longrightarrow> contraryToExemplar a"
    "\<forall> a. contraryToExemplar a \<longrightarrow> againstLaw a"
  shows "againstReason fault \<and> againstLaw fault"
  using assms by blast

lemma the_augustinian_privation_argument_requires_a_nature_in_which_the_due_good_is_missing:
  fixes defect :: "'h"
    and missingDue contraryToNature :: "'h \<Rightarrow> bool"
  assumes "missingDue defect"
    "\<forall> d. missingDue d \<longrightarrow> contraryToNature d"
  shows "missingDue defect \<and> contraryToNature defect"
  using assms by blast

lemma the_rational_form_supplies_the_specifically_human_measure_for_a_vicious_disposition:
  fixes habit :: "'h"
    and againstReason fittingHuman vice :: "'h \<Rightarrow> bool"
  assumes "vice habit"
    "\<forall> h. vice h \<longrightarrow> againstReason h"
    "\<forall> h. fittingHuman h \<longrightarrow> \<not> againstReason h"
  shows "againstReason habit \<and> \<not> fittingHuman habit"
proof -
  note nature = vice_is_contrary_to_specifically_human_nature[where h=habit and againstReason=againstReason and accordingToHumanNature=fittingHuman and vice=vice, OF assms]
  from nature assms(1,2) show ?thesis by blast
qed

end
