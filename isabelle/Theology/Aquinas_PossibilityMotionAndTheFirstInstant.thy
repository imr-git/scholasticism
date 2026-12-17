theory Aquinas_PossibilityMotionAndTheFirstInstant
  imports Aquinas_TheCreatedPrinciplesPresupposedByNaturalGeneration Lombard_Trinitarian_Witness_Arguments Lombard_Creation_And_Impeccability_Arguments
begin

lemma assuming_that_prior_possibility_requires_informed_matter_places_the_world_before_its_beginning:
  fixes beforeWorld :: "'kind"
    and possible matterPresent formedMatter worldPresent :: "'kind \<Rightarrow> bool"
  assumes "possible beforeWorld \<and> \<not> worldPresent beforeWorld"
    "\<forall> t. possible t \<longrightarrow> matterPresent t"
    "\<forall> t. matterPresent t \<longrightarrow> formedMatter t"
    "\<forall> t. formedMatter t \<longrightarrow> worldPresent t"
  shows "False"
  using assms by blast

lemma projecting_an_incorruptibles_power_back_across_its_origin_requires_more_than_unending_persistence:
  fixes presentPower existsAt worldAt :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. presentPower t"
    "\<forall> t. presentPower t \<longrightarrow> existsAt t"
    "\<forall> t. existsAt t \<longrightarrow> worldAt t"
  shows "(\<forall> t. worldAt t) \<and> \<not> (\<exists> t. \<not> worldAt t)"
  using assms by blast

lemma ungenerated_matter_and_heaven_exclude_a_beginning_only_if_every_beginning_is_a_generation:
  fixes matter heaven :: "'kind"
    and began generated :: "'kind \<Rightarrow> bool"
  assumes "\<not> generated matter \<and> \<not> generated heaven"
    "\<forall> x. began x \<longrightarrow> generated x"
  shows "(\<not> began matter \<and> \<not> began heaven) \<and> \<not> (began matter \<or> began heaven)"
  using assms by blast

lemma an_argued_void_before_the_world_requires_an_already_existing_place_capable_of_receiving_its_body:
  fixes site :: "'kind"
    and receptive occupied void :: "'kind \<Rightarrow> bool"
  assumes "receptive site \<and> \<not> occupied site"
    "\<forall> x. void x \<longleftrightarrow> receptive x \<and> \<not> occupied x"
    "\<forall> x. \<not> void x"
  shows "False"
  using assms by blast

lemma if_every_new_motion_requires_an_earlier_motion_no_motion_can_be_first:
  fixes firstMove :: "'kind"
    and motion :: "'kind \<Rightarrow> bool"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "motion firstMove"
    "\<forall> x. motion x \<longrightarrow> (\<exists> y. motion y \<and> before y x)"
  shows "(\<exists> y. motion y \<and> before y firstMove) \<and> \<not> (\<forall> y. motion y \<longrightarrow> \<not> before y firstMove)"
  using assms by blast

lemma dividing_agents_into_natural_and_voluntary_yields_prior_change_only_if_waiting_also_requires_it:
  fixes start :: "'kind"
    and natural voluntary alteration elapsed priorMotion :: "'kind \<Rightarrow> bool"
  assumes "natural start \<or> voluntary start"
    "\<forall> x. natural x \<longrightarrow> alteration x"
    "\<forall> x. voluntary x \<longrightarrow> alteration x \<or> elapsed x"
    "\<forall> x. alteration x \<longrightarrow> priorMotion x"
    "\<forall> x. elapsed x \<longrightarrow> priorMotion x"
  shows "priorMotion start \<and> (alteration start \<or> elapsed start)"
  using assms by blast

lemma a_now_that_always_ends_an_earlier_interval_and_starts_a_later_one_cannot_be_either_endpoint:
  fixes instant :: "'kind"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t. \<exists> e. before e t"
    "\<forall> t. \<exists> l. before t l"
  shows "(\<exists> e. before e instant) \<and> (\<exists> l. before instant l) \<and> \<not> (\<forall> e. \<not> before e instant)"
  using assms by blast

lemma the_dilemma_of_natural_and_temporal_priority_depends_on_taking_every_priority_in_duration_as_cosmic_time:
  fixes divinePriority :: "'kind"
    and naturalPriority durationPriority timeBefore worldWithoutBeginning :: "'kind \<Rightarrow> bool"
  assumes "naturalPriority divinePriority \<or> durationPriority divinePriority"
    "\<forall> k. naturalPriority k \<longrightarrow> worldWithoutBeginning k"
    "\<forall> k. durationPriority k \<longrightarrow> timeBefore k"
    "\<not> timeBefore divinePriority"
  shows "worldWithoutBeginning divinePriority \<and> \<not> durationPriority divinePriority"
  using assms by blast

lemma three_sufficient_causal_respects_entail_an_always_present_world_only_on_an_additional_rule_of_coexistence:
  fixes finalCause exemplaryCause efficientCause worldAt :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. finalCause t \<and> exemplaryCause t \<and> efficientCause t"
    "\<forall> t. finalCause t \<longrightarrow> exemplaryCause t \<longrightarrow> efficientCause t \<longrightarrow> worldAt t"
  shows "(\<forall> t. worldAt t) \<and> ((\<exists> t. \<not> worldAt t) \<longrightarrow> \<not> (\<forall> t. finalCause t \<longrightarrow> exemplaryCause t \<longrightarrow> efficientCause t \<longrightarrow> worldAt t))"
  using assms by blast

lemma identifying_the_agent_and_its_eternal_action_still_leaves_the_temporal_transfer_to_the_effect_to_be_proved:
  fixes divineBeing action world :: "'kind"
    and eternal :: "'kind \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "action = divineBeing"
    "eternal divineBeing"
    "produces action world"
  shows "eternal action \<and> ((\<forall> x y. eternal x \<longrightarrow> produces x y \<longrightarrow> eternal y) \<longrightarrow> eternal world)"
  using assms by metis

lemma wisdoms_priority_to_all_created_things_excludes_counting_wisdom_among_those_things:
  fixes wisdom world :: "'person"
    and creature :: "'person \<Rightarrow> bool"
    and prior :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. creature x \<longrightarrow> prior wisdom x"
    "\<forall> x. \<not> prior x x"
    "creature world"
  shows "(prior wisdom world \<and> \<not> creature wisdom) \<and> wisdom \<noteq> world"
  using priority_to_every_creature_excludes_being_a_creature[where wisdom=wisdom and creature=creature and prior=prior, OF assms(1,2)] assms by metis

lemma predestination_of_christs_human_glory_is_compatible_with_the_persons_priority_to_the_world_and_a_later_reception_in_the_flesh:
  fixes prior later :: "'kind"
    and personExists humanExists humanGlory :: "'kind \<Rightarrow> bool"
    and decreed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. personExists t"
    "\<not> humanExists prior"
    "humanExists later"
    "\<forall> t. humanGlory t \<longrightarrow> humanExists t"
    "decreed prior \<and> humanGlory later"
  shows "(personExists prior \<and> decreed prior \<and> \<not> humanGlory prior) \<and> (personExists later \<and> humanGlory later) \<and> \<not> (\<forall> t. decreed t \<longrightarrow> humanGlory t)"
  using the_man_who_begins_according_to_humanity_can_preexist_according_to_person[where prior=prior and incarnation=later and personExists=personExists and humanExists=humanExists, OF assms(1,2,3)] assms by blast

lemma freedom_about_the_duration_of_a_created_effect_blocks_necessity_of_its_beginningless_duration:
  fixes willedAlways worldAlways :: "'kind \<Rightarrow> bool"
  assumes "\<forall> h. worldAlways h \<longrightarrow> willedAlways h"
    "\<exists> h. \<not> willedAlways h"
  shows "(\<exists> h. \<not> willedAlways h \<and> \<not> worldAlways h) \<and> \<not> (\<forall> h. worldAlways h)"
  using beginningless_duration_does_not_follow_necessarily[where willedAlways=willedAlways and alwaysExists=worldAlways, OF assms] assms by blast

lemma refuting_a_world_that_begins_from_an_already_existing_rest_does_not_refute_a_world_whose_movable_subjects_begin:
  fixes eternalRest firstCreation :: "'kind"
    and positsPriorRest excluded begins :: "'kind \<Rightarrow> bool"
  assumes "(begins eternalRest \<and> positsPriorRest eternalRest) \<and> (begins firstCreation \<and> \<not> positsPriorRest firstCreation)"
    "\<forall> x. excluded x \<longleftrightarrow> positsPriorRest x"
  shows "(excluded eternalRest \<and> \<not> excluded firstCreation) \<and> \<not> (\<forall> x. begins x \<longrightarrow> excluded x)"
  using assms by blast

lemma holding_that_ancient_motion_is_the_best_supported_option_does_not_amount_to_a_necessary_demonstration:
  fixes ancient initial :: "'kind"
    and support :: "'kind \<Rightarrow> nat"
    and admissible excludedAlternative necessary :: "'kind \<Rightarrow> bool"
  assumes "support initial < support ancient"
    "admissible initial \<and> \<not> excludedAlternative initial"
    "necessary ancient \<longrightarrow> excludedAlternative initial"
  shows "(support initial < support ancient \<and> \<not> necessary ancient) \<and> ancient \<noteq> initial"
  using assms by (metis less_irrefl)

lemma active_power_and_consistency_can_supply_possibility_even_without_a_material_passive_capacity:
  fixes world :: "'kind"
    and producible consistent passiveMaterial possible :: "'kind \<Rightarrow> bool"
  assumes "producible world"
    "consistent world"
    "\<not> passiveMaterial world"
    "\<forall> x. possible x \<longleftrightarrow> producible x \<or> consistent x \<or> passiveMaterial x"
  shows "((producible world \<and> consistent world) \<and> possible world) \<and> \<not> (\<forall> x. possible x \<longrightarrow> passiveMaterial x)"
  using assms by blast

lemma an_indestructible_thing_can_exist_from_a_first_stage_and_persist_at_every_later_stage:
  fixes bearer :: "'kind"
    and existsAt :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> n. existsAt bearer n \<longleftrightarrow> 1 \<le> n"
  shows "(\<not> existsAt bearer 0 \<and> existsAt bearer 1) \<and> (\<forall> n. existsAt bearer n \<longrightarrow> existsAt bearer (n+1))"
  using assms by simp

lemma absence_of_a_subject_for_matter_and_of_a_contrary_for_heaven_excludes_two_modes_of_generation:
  fixes matter heaven :: "'kind"
    and generated created hasSubstrate hasContrary :: "'kind \<Rightarrow> bool"
  assumes "\<not> hasSubstrate matter \<and> \<not> hasContrary heaven"
    "generated matter \<longrightarrow> hasSubstrate matter"
    "generated heaven \<longrightarrow> hasContrary heaven"
    "created matter \<and> created heaven"
  shows "(created matter \<and> \<not> generated matter) \<and> (created heaven \<and> \<not> generated heaven) \<and> \<not> (\<forall> x. created x \<longrightarrow> generated x)"
  using assms by blast

lemma absence_of_an_occupied_place_cannot_establish_a_void_when_there_is_no_spatial_receptacle:
  fixes room beforeWorld :: "'kind"
    and place occupied void :: "'kind \<Rightarrow> bool"
  assumes "place room \<and> \<not> occupied room"
    "\<not> place beforeWorld \<and> \<not> occupied beforeWorld"
    "\<forall> s. void s \<longleftrightarrow> place s \<and> \<not> occupied s"
  shows "(void room \<and> \<not> void beforeWorld) \<and> \<not> (\<forall> s. \<not> occupied s \<longrightarrow> void s)"
  using assms by blast

lemma a_first_moving_subject_can_move_throughout_its_duration_without_transitioning_from_an_earlier_rest:
  fixes firstBody :: "'person"
    and existsAt movesAt :: "'person \<Rightarrow> nat \<Rightarrow> bool"
  assumes "existsAt firstBody 0"
    "\<forall> n. existsAt firstBody n \<longrightarrow> movesAt firstBody n"
  shows "movesAt firstBody 0 \<and> \<not> (\<exists> n. existsAt firstBody n \<and> \<not> movesAt firstBody n)"
  using assms by blast

lemma a_work_that_supplies_its_temporal_measure_does_not_wait_for_an_independently_available_time:
  fixes builder creation :: "'kind"
    and presupposesTime waits :: "'kind \<Rightarrow> bool"
  assumes "waits builder"
    "\<forall> x. waits x \<longrightarrow> presupposesTime x"
    "\<not> presupposesTime creation"
  shows "(presupposesTime builder \<and> \<not> waits creation) \<and> builder \<noteq> creation"
  using assms by metis

lemma a_time_with_a_first_instant_still_has_both_an_earlier_and_a_later_instant_at_every_positive_stage:
  fixes first :: "nat"
  assumes "first = 0"
  shows "(\<not> (\<exists> n. n < first)) \<and> (\<forall> n :: nat. (\<exists> e. e < n+1) \<and> (\<exists> l. n+1 < l))"
  using assms by auto

lemma a_real_priority_of_eternity_can_be_affirmed_without_any_earlier_member_of_cosmic_time:
  fixes comparison :: "'kind"
    and priorityOfEternity imaginesEarlier realEarlier :: "'kind \<Rightarrow> bool"
  assumes "priorityOfEternity comparison"
    "imaginesEarlier comparison"
    "\<not> realEarlier comparison"
  shows "(priorityOfEternity comparison \<and> imaginesEarlier comparison) \<and> \<not> (\<forall> x. imaginesEarlier x \<longrightarrow> realEarlier x)"
  using assms by blast

lemma a_sufficient_will_can_realize_the_beginning_it_specifies_without_realizing_a_beginningless_world:
  fixes decree :: "'kind"
    and sufficient willsBeginning realizesBeginning beginningless :: "'kind \<Rightarrow> bool"
  assumes "sufficient decree \<and> willsBeginning decree"
    "\<forall> w. sufficient w \<longrightarrow> willsBeginning w \<longrightarrow> realizesBeginning w"
    "\<forall> w. realizesBeginning w \<longrightarrow> \<not> beginningless w"
  shows "(realizesBeginning decree \<and> \<not> beginningless decree) \<and> \<not> (\<forall> w. sufficient w \<longrightarrow> beginningless w)"
  using assms by blast

lemma the_permanence_of_a_plan_is_compatible_with_the_temporal_boundary_in_its_content:
  fixes earlier beginning :: "'kind"
    and planned present specified :: "'kind \<Rightarrow> bool"
  assumes "\<not> specified earlier \<and> specified beginning"
    "\<forall> t. planned t"
    "\<forall> t. present t \<longleftrightarrow> specified t"
  shows "(planned earlier \<and> present beginning) \<and> \<not> (\<forall> t. planned t \<longrightarrow> present t)"
  using an_enduring_plan_with_a_specified_beginning_need_not_have_an_always_present_work[where earlier=earlier and beginning=beginning and planned=planned and existsAt=present and specifiedFor=specified, OF assms] by blast

end
