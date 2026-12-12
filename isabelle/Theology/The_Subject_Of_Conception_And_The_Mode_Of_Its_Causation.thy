theory The_Subject_Of_Conception_And_The_Mode_Of_Its_Causation
  imports The_First_Instant_The_Prior_Interval_And_The_Rational_Soul
begin

lemma the_need_for_something_to_exist_when_assumed_does_not_itself_require_that_it_exist_at_a_strictly_earlier_time:
  fixes before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and priorExistence union :: "'t"
  assumes "priorExistence = union"
    "\<forall> t. \<not> before t t"
  shows "\<not> before priorExistence union"
  using assms by auto

lemma the_first_assumption_of_the_soul_and_of_the_flesh_can_be_simultaneous_with_the_completion_of_conception:
  fixes conception soul flesh :: "'t"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "soul = conception"
    "flesh = conception"
    "\<forall> t. \<not> before t t"
  shows "(soul = flesh \<and> \<not> before soul flesh) \<and> flesh = conception"
proof -
  have prior: "soul = flesh \<and> \<not> before soul flesh" by (rule mediation_by_the_soul_does_not_put_its_assumption_at_an_earlier_time[where conception=conception and soulUnion=soul and fleshUnion=flesh and earlier=before, OF assms])
  from prior assms(2) show ?thesis by blast
qed

lemma completion_at_a_terminus_implies_a_further_delay_of_assumption_only_if_the_terminus_itself_is_excluded:
  fixes terminus assumption :: "'t"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "before terminus assumption"
    "\<forall> t. \<not> before t t"
  shows "terminus \<noteq> assumption"
  using assms by auto

lemma the_same_instant_can_satisfy_being_conceived_being_complete_and_being_animated_without_a_gap:
  fixes conceiving complete animated :: "'t \<Rightarrow> bool"
    and threshold :: "'t"
  assumes "conceiving threshold"
    "\<forall> t. conceiving t \<longrightarrow> complete t \<and> animated t"
  shows "\<exists> t. conceiving t \<and> complete t \<and> animated t"
  using assms by blast

lemma a_prior_imperfect_stage_in_every_generated_thing_would_give_a_stage_before_union_only_if_union_were_a_later_acquired_perfection:
  fixes born notYetUnited :: "'t \<Rightarrow> bool"
    and start :: "'t"
  assumes "born start"
    "\<forall> t. born t \<longrightarrow> (\<exists> s. notYetUnited s)"
  shows "\<exists> s. notYetUnited s"
  using assms by blast

lemma the_descent_of_the_word_excludes_the_model_of_an_independent_human_subject_rising_into_union:
  fixes first :: "'t"
    and assumed independent :: "'t \<Rightarrow> bool"
    and ascent :: "bool"
  assumes "assumed first"
    "\<forall> t. assumed t \<longrightarrow> \<not> independent t"
    "ascent \<longrightarrow> independent first"
  shows "assumed first \<and> \<not> ascent"
proof -
  have prior: "\<not> independent first" by (rule the_assumed_humanity_does_not_begin_as_an_independent_preexisting_person[where firstInstant=first and personalAssumption=assumed and independentHypostasis=independent, OF assms(1,2)])
  from prior assms(1,3) show ?thesis by blast
qed

lemma the_rule_of_faith_excludes_any_first_stage_of_christs_conceived_flesh_apart_from_the_word:
  fixes christsConceivedFlesh assumed :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. christsConceivedFlesh t \<longrightarrow> assumed t"
  shows "\<not> (\<exists> t. christsConceivedFlesh t \<and> \<not> assumed t)"
  using assms by blast

lemma being_a_natural_son_gives_a_natural_mode_of_origin_only_if_the_nature_received_determines_the_manner_of_receiving_it:
  fixes naturalSon naturallyConceived :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "naturalSon christ"
    "\<forall> p. naturalSon p \<longrightarrow> naturallyConceived p"
  shows "naturallyConceived christ"
  using assms by blast

lemma the_healed_blind_person_can_see_by_a_natural_power_received_in_an_extraordinary_way:
  fixes naturallySees miraculouslyRestored naturalAcquisition :: "'p \<Rightarrow> bool"
    and healed :: "'p"
  assumes "naturallySees healed"
    "miraculouslyRestored healed"
    "\<forall> p. miraculouslyRestored p \<longrightarrow> \<not> naturalAcquisition p"
  shows "(naturallySees healed \<and> \<not> naturalAcquisition healed) \<and> \<not> (\<forall> p. naturallySees p \<longrightarrow> naturalAcquisition p)"
  using assms by blast

lemma attributing_conception_to_mary_would_exclude_a_miraculous_agent_only_if_her_attribution_were_principal_efficiency:
  fixes attributedToMary creatureOnly miraculous :: "'e \<Rightarrow> bool"
    and event :: "'e"
  assumes "attributedToMary event"
    "\<forall> e. attributedToMary e \<longrightarrow> creatureOnly e"
    "\<forall> e. creatureOnly e \<longrightarrow> \<not> miraculous e"
  shows "\<not> miraculous event"
  using assms by blast

lemma the_mothers_furnishing_of_matter_explains_why_conception_can_be_attributed_to_her_without_principal_efficient_agency:
  fixes mother :: "'p"
    and prepared directlyFormed furnished calledConceiving :: "'p \<Rightarrow> bool"
  assumes "prepared mother"
    "\<forall> p. prepared p \<longrightarrow> furnished p"
    "\<not> directlyFormed mother"
    "\<forall> p. furnished p \<longrightarrow> calledConceiving p"
  shows "calledConceiving mother \<and> \<not> directlyFormed mother"
proof -
  have prior: "furnished mother \<and> \<not> directlyFormed mother" by (rule a_prior_act_of_preparation_is_distinct_from_immediate_efficient_formation[where mary=mother and preparedMaterial=prepared and directlyFormed=directlyFormed and furnishedMaterial=furnished, OF assms(1-3)])
  from prior assms(4) show ?thesis by blast
qed

lemma calling_the_entire_change_natural_from_its_receptive_principle_requires_a_sufficiency_claim:
  fixes naturalReception whollyNatural :: "'e \<Rightarrow> bool"
    and event :: "'e"
  assumes "naturalReception event"
    "\<forall> e. naturalReception e \<longrightarrow> whollyNatural e"
  shows "whollyNatural event"
  using assms by blast

lemma natural_receptivity_does_not_make_the_whole_change_natural_without_the_proper_agent_acting_in_the_usual_fashion:
  fixes reception ordinaryMode whollyNatural :: "'e \<Rightarrow> bool"
    and event :: "'e"
  assumes "reception event"
    "\<not> ordinaryMode event"
    "\<forall> e. whollyNatural e \<longrightarrow> ordinaryMode e"
  shows "(reception event \<and> \<not> whollyNatural event) \<and> \<not> (\<forall> e. reception e \<longrightarrow> whollyNatural e)"
  using assms by blast

lemma dionysiuss_formula_predicates_a_human_work_and_an_extraordinary_manner_of_one_action:
  fixes humanWork surpassesOrdinary :: "'e \<Rightarrow> bool"
    and conception :: "'e"
  assumes "humanWork conception \<and> surpassesOrdinary conception"
  shows "(\<exists> e. humanWork e \<and> surpassesOrdinary e) \<and> \<not> (\<forall> e. humanWork e \<longrightarrow> \<not> surpassesOrdinary e)"
  using assms by blast

end
