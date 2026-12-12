theory Circumstances_Harm_And_Foreseeability
  imports The_Object_Of_Fault_And_The_Freedom_Of_Its_Cause
begin

lemma excluding_accidental_circumstances_from_specific_form_would_fix_gravity_only_if_gravity_were_entirely_constant_within_a_species:
  fixes x y :: "'a"
    and species :: "'a \<Rightarrow> 'k"
    and gravity :: "'a \<Rightarrow> nat"
  assumes "species x = species y"
    "\<forall> a b. species a = species b \<longrightarrow> gravity a = gravity b"
  shows "gravity x = gravity y"
  using assms by blast

lemma a_circumstance_that_leaves_specific_kind_unchanged_can_still_affect_the_gravity_of_this_particular_act:
  fixes x y :: "'a"
    and species :: "'a \<Rightarrow> 'k"
    and gravity :: "'a \<Rightarrow> nat"
  assumes "species x = species y"
    "gravity x < gravity y"
  shows "\<not> (\<forall> a b. species a = species b \<longrightarrow> gravity a = gravity b)"
  using assms by (metis less_irrefl)

lemma the_objectors_dilemma_would_exclude_aggravating_circumstances_only_if_both_horns_truly_excluded_them:
  fixes circumstance :: "'c"
    and bad newKind aggravates :: "'c \<Rightarrow> bool"
  assumes "bad circumstance \<or> \<not> bad circumstance"
    "\<forall> c. bad c \<longrightarrow> newKind c"
    "\<forall> c. newKind c \<longrightarrow> \<not> aggravates c"
    "\<forall> c. \<not> bad c \<longrightarrow> \<not> aggravates c"
  shows "\<not> aggravates circumstance"
  using assms by blast

lemma the_quantity_taken_can_intensify_a_prior_injustice_even_when_quantity_alone_has_no_intrinsic_moral_polarity:
  fixes large small :: "'a"
    and neutralQuantity theft :: "'a \<Rightarrow> bool"
    and largerLoss graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "neutralQuantity large \<and> neutralQuantity small"
    "theft large \<and> theft small"
    "largerLoss large small"
    "\<forall> x y. theft x \<longrightarrow> theft y \<longrightarrow> largerLoss x y \<longrightarrow> graver x y"
  shows "(neutralQuantity large \<and> neutralQuantity small) \<and> graver large small"
proof -
  note r = quantity_can_aggravate_an_existing_wrong[where largerLoss=largerLoss and graverTheft=graver and theft=theft and large=large and small=small, OF assms(2-4)]
  from assms(1) r show ?thesis by (rule conjI)
qed

lemma assigning_circumstances_to_conversion_excludes_their_effect_on_malice_only_if_conversion_cannot_affect_aversion:
  fixes time :: "'c"
    and pertainsToChoice affectsAversion affectsMalice :: "'c \<Rightarrow> bool"
  assumes "pertainsToChoice time"
    "\<forall> c. pertainsToChoice c \<longrightarrow> \<not> affectsAversion c"
    "\<forall> c. affectsMalice c \<longrightarrow> affectsAversion c"
  shows "\<not> affectsMalice time"
  using assms by blast

lemma failure_to_observe_due_time_can_be_a_departure_from_reason_in_the_action_and_therefore_from_the_further_divine_order:
  fixes act :: "'a"
    and dueTime reasonOrdered divineOrderPreserved :: "'a \<Rightarrow> bool"
  assumes "\<not> dueTime act"
    "\<forall> a. reasonOrdered a \<longrightarrow> dueTime a"
    "\<forall> a. divineOrderPreserved a \<longrightarrow> reasonOrdered a"
  shows "\<not> reasonOrdered act \<and> \<not> divineOrderPreserved act"
  using assms by blast

lemma a_difference_in_blame_when_a_circumstance_is_unknowingly_missed_shows_that_it_can_enter_the_comparison_of_gravity:
  fixes knowing unaware :: "'a"
    and blame :: "'a \<Rightarrow> nat"
    and sameBasicAct :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "sameBasicAct knowing unaware"
    "blame unaware < blame knowing"
  shows "\<not> (\<forall> x y. sameBasicAct x y \<longrightarrow> blame x = blame y)"
  using assms by (metis less_irrefl)

lemma two_disorders_of_a_gift_can_multiply_grounds_of_fault_without_creating_a_second_specific_kind:
  fixes one two :: "'a"
    and wrongRecipient wrongTime :: "'a \<Rightarrow> bool"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "wrongRecipient one \<and> \<not> wrongTime one"
    "wrongRecipient two \<and> wrongTime two"
    "kind one = kind two"
  shows "(kind one = kind two \<and> one \<noteq> two) \<and> \<not> (\<forall> a b. kind a = kind b \<longrightarrow> wrongTime b \<longrightarrow> wrongTime a)"
  using assms by metis

lemma a_rule_excluding_every_consequence_later_than_the_act_would_exclude_even_a_greater_intended_harm:
  fixes intendedHarm :: "'h"
    and subsequent intended aggravates :: "'h \<Rightarrow> bool"
  assumes "intended intendedHarm \<and> subsequent intendedHarm"
    "\<forall> h. subsequent h \<longrightarrow> \<not> aggravates h"
  shows "intended intendedHarm \<and> \<not> aggravates intendedHarm"
  using assms by blast

lemma an_intended_and_foreseen_harm_can_be_the_object_of_choice_even_though_its_occurrence_is_later:
  fixes harm :: "'h"
    and later intended foreseen chosen direct :: "'h \<Rightarrow> bool"
  assumes "later harm \<and> intended harm \<and> foreseen harm"
    "\<forall> h. intended h \<longrightarrow> foreseen h \<longrightarrow> chosen h"
    "\<forall> h. chosen h \<longrightarrow> direct h"
  shows "(later harm \<and> direct harm) \<and> \<not> (\<forall> h. later h \<longrightarrow> \<not> direct h)"
  using assms by blast

lemma job_on_the_inability_to_injure_god_would_rank_every_human_injury_above_a_wrong_in_worship_only_if_harm_were_the_only_measure:
  fixes againstNeighbor againstGod :: "'a"
    and damage blame :: "'a \<Rightarrow> nat"
  assumes "damage againstGod < damage againstNeighbor"
    "\<forall> x y. damage x < damage y \<longrightarrow> blame x < blame y"
  shows "blame againstGod < blame againstNeighbor"
  using assms by blast

lemma an_act_can_assail_something_dedicated_to_god_without_damaging_the_divine_substance_and_so_harm_alone_does_not_measure_its_disorder:
  fixes profanation injury :: "'a"
    and harmsDivineSubstance violatesSacred :: "'a \<Rightarrow> bool"
    and physicalDamage disorder :: "'a \<Rightarrow> nat"
  assumes "violatesSacred profanation \<and> \<not> harmsDivineSubstance profanation"
    "physicalDamage profanation < physicalDamage injury"
    "disorder injury < disorder profanation"
  shows "(violatesSacred profanation \<and> \<not> harmsDivineSubstance profanation) \<and> \<not> (\<forall> x y. physicalDamage x < physicalDamage y \<longrightarrow> disorder x < disorder y)"
  using assms by (metis less_asym)

lemma a_higher_rank_of_the_good_lost_would_settle_relative_gravity_only_if_the_two_agents_bore_comparable_responsibility_for_the_losses:
  fixes temptation injury :: "'a"
    and lost :: "'a \<Rightarrow> 'g"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and worse :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "higher (lost temptation) (lost injury)"
    "\<forall> a b. higher (lost a) (lost b) \<longrightarrow> worse a b"
  shows "worse temptation injury"
  using assms by blast

lemma another_persons_loss_of_grace_requires_that_persons_own_will_and_is_not_sufficiently_caused_by_someone_elses_suggestion:
  fixes person :: "'p"
    and solicited consents losesGrace :: "'p \<Rightarrow> bool"
  assumes "solicited person"
    "\<not> consents person"
    "\<forall> p. losesGrace p \<longrightarrow> consents p"
  shows "(solicited person \<and> \<not> losesGrace person) \<and> \<not> (\<forall> p. solicited p \<longrightarrow> losesGrace p)"
  using assms by blast

lemma augustines_measure_by_loss_of_natural_integrity_compares_vices_in_the_respect_in_which_they_impair_nature:
  fixes greater lesser :: "'a"
    and lostIntegrity naturalMalice :: "'a \<Rightarrow> nat"
  assumes "lostIntegrity lesser < lostIntegrity greater"
    "\<forall> a. naturalMalice a = lostIntegrity a"
  shows "naturalMalice lesser < naturalMalice greater \<and> greater \<noteq> lesser"
  using assms by (metis less_irrefl)

lemma a_necessary_unforeseen_effect_and_a_merely_accidental_unforeseeable_injury_do_not_have_one_rule_of_direct_aggravation:
  fixes accidental intrinsic :: "'h"
    and perSe direct intended foreseen foreseeable accidentalImputation accidentalAggravation :: "'h \<Rightarrow> bool"
  assumes "\<not> intended accidental \<and> \<not> foreseeable accidental"
    "\<forall> h. accidentalImputation h \<longrightarrow> intended h \<or> foreseeable h"
    "\<forall> h. accidentalAggravation h \<longrightarrow> accidentalImputation h"
    "perSe intrinsic"
    "\<forall> h. perSe h \<longrightarrow> direct h"
    "\<not> intended intrinsic \<and> \<not> foreseen intrinsic"
  shows "(\<not> accidentalAggravation accidental \<and> direct intrinsic) \<and> \<not> (\<forall> h. \<not> intended h \<longrightarrow> \<not> foreseen h \<longrightarrow> \<not> direct h)"
proof -
  note acc = a_consequence_outside_intent_and_foresight_need_not_aggravate[where intended=intended and foreseeable=foreseeable and imputable=accidentalImputation and aggravates=accidentalAggravation and consequence=accidental, OF assms(1-3)]
  from acc assms(4-6) show ?thesis by blast
qed

end
