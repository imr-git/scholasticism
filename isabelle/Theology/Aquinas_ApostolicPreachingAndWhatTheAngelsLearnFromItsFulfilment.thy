theory Aquinas_ApostolicPreachingAndWhatTheAngelsLearnFromItsFulfilment
  imports Aquinas_TheTeachersDemonstrationAndTheLearnersOwnAct Lombard_Missions_And_Guardians_Arguments
begin

lemma the_argument_from_ephesians_to_humans_illuminating_angels_requires_identifying_the_church_and_the_mode_of_disclosure:
  fixes preacher angel :: "'agent"
    and conversion :: "'event"
    and helps sees :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
    and illuminates :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "helps preacher conversion"
    "sees angel conversion"
    "\<not> illuminates preacher angel"
  shows "(\<exists> e. helps preacher e \<and> sees angel e) \<and> \<not> (\<forall> x y e. helps x e \<longrightarrow> sees y e \<longrightarrow> illuminates x y)"
  using assms by blast

lemma hearing_the_son_immediately_through_his_human_voice_is_distinct_from_being_illuminated_as_a_higher_angel:
  fixes speech intellectual :: "'mode"
    and receives authorizes :: "'mode \<Rightarrow> bool"
  assumes "receives speech"
    "\<not> authorizes speech"
    "authorizes intellectual"
  shows "(receives speech \<and> speech \<noteq> intellectual) \<and> \<not> (\<forall> m. receives m \<longrightarrow> authorizes m)"
  using assms by metis

lemma a_future_place_among_higher_orders_and_a_present_capacity_to_teach_in_that_order_are_independent:
  fixes human angel :: "'agent"
    and present promised :: "'agent \<Rightarrow> nat"
  assumes "present human < present angel"
    "promised angel < promised human"
  shows "(present human < present angel \<and> promised angel < promised human) \<and> \<not> (\<forall> x y. promised y < promised x \<longrightarrow> present y < present x)"
  using assms by (metis less_asym less_irrefl)

lemma the_dionysian_order_of_illumination_excludes_its_reverse_when_it_implies_a_strict_order_of_teachers:
  fixes angel human :: "'agent"
    and above illum :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "above angel human"
    "\<forall> x y. above x y \<longrightarrow> \<not> above y x"
    "\<forall> x y. illum x y \<longrightarrow> above x y"
  shows "\<not> illum human angel \<and> \<not> (\<forall> x y. above x y \<longrightarrow> illum y x)"
  using assms by blast

lemma disclosing_a_hidden_human_thought_to_an_angel_need_not_confer_the_light_by_which_an_angel_knows_divine_things:
  fixes human angel :: "'agent"
    and speaks illum higher :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and privateThought revealed :: "'agent \<Rightarrow> bool"
  assumes "speaks human angel"
    "\<not> higher human angel"
    "\<forall> x y. illum x y \<longrightarrow> higher x y"
    "privateThought human"
    "\<forall> x y. privateThought x \<longrightarrow> speaks x y \<longrightarrow> revealed x"
  shows "(speaks human angel \<and> \<not> illum human angel \<and> revealed human) \<and> \<not> (\<forall> x y. speaks x y \<longrightarrow> illum x y)"
  using a_human_can_disclose_a_concept_to_an_angel_without_illuminating_it[where human=human and angel=angel and speaks=speaks and illuminates=illum and ranksHigher=higher, OF assms(1-3)] assms(4,5) by blast

lemma the_heavenly_churchs_prior_knowledge_and_the_manifestation_of_the_gentiles_conversion_supply_distinct_readings_of_ephesians:
  fixes earlier later :: "'time"
    and plan event :: "'object"
    and known :: "'time \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "known earlier plan"
    "\<not> known earlier event"
    "known later event"
  shows "(known earlier plan \<and> known later event \<and> plan \<noteq> event \<and> earlier \<noteq> later) \<and> \<not> (\<forall> x. known later x \<longrightarrow> known earlier x)"
  using assms by metis

lemma seeing_the_fulfilment_in_common_does_not_make_every_angel_equally_uninformed_before_the_apostolic_proclamation:
  fixes herald lower :: "'angel"
    and informed completeBefore completeAfter :: "'angel \<Rightarrow> bool"
  assumes "informed herald"
    "\<not> completeBefore herald"
    "\<not> informed lower"
    "\<forall> a. completeBefore a \<longrightarrow> informed a"
    "\<forall> a. completeAfter a"
  shows "(\<exists> a. informed a \<and> \<not> completeBefore a \<and> completeAfter a) \<and> (\<exists> a. \<not> informed a \<and> \<not> completeBefore a \<and> completeAfter a) \<and> \<not> (\<forall> a. completeAfter a \<longrightarrow> \<not> informed a)"
  using the_heralds_partial_advance_disclosure_and_the_other_angels_later_discovery_can_both_end_in_full_knowledge_of_the_event[where herald=herald and lower=lower and informed=informed and completeBefore=completeBefore and completeAfter=completeAfter, OF assms] by blast

lemma one_speaker_can_instruct_by_an_audible_human_act_without_that_act_being_an_unmediated_divine_illumination:
  fixes word :: "'speaker"
    and address :: "'act"
    and byWhom :: "'act \<Rightarrow> 'speaker"
    and audible immediateAsDivine :: "'act \<Rightarrow> bool"
  assumes "byWhom address = word"
    "audible address \<and> \<not> immediateAsDivine address"
  shows "(byWhom address = word \<and> audible address) \<and> \<not> (\<forall> a. byWhom a = word \<longrightarrow> immediateAsDivine a)"
  using assms by blast

lemma a_seed_can_exceed_a_small_tree_in_the_height_it_can_reach_while_being_shorter_now:
  fixes seed smallTree :: "'living"
    and now attainable :: "'living \<Rightarrow> nat"
  assumes "now seed < now smallTree"
    "attainable smallTree < attainable seed"
  shows "seed \<noteq> smallTree \<and> \<not> (\<forall> x y. attainable y < attainable x \<longrightarrow> now y < now x)"
  using assms by (metis less_asym less_irrefl)

end
