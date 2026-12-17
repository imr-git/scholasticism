theory Aquinas_TheLightOfJudgmentAndTheNaturalHistoryOfAnimals
  imports Aquinas_ParticipationSenseAndTheAgentThatMakesAPotentialObjectIntelligible
begin

lemma the_priority_of_a_known_mirror_yields_an_objection_to_seeing_an_exemplar_as_object_in_this_life:
  fixes pilgrim :: "'knower"
    and mirror stone :: "'object"
    and readsIn :: "'knower \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
    and sees :: "'knower \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "\<forall> p obj m. readsIn p obj m \<longrightarrow> sees p m"
    "\<not> sees pilgrim mirror"
  shows "\<not> readsIn pilgrim stone mirror \<and> \<not> (\<forall> obj. readsIn pilgrim obj mirror)"
  using assms by blast

lemma ascending_from_a_created_effect_in_knowledge_can_reverse_the_order_of_its_dependence_in_being:
  fixes effect cause :: "'thing"
    and firstInInquiry firstInBeing :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "firstInInquiry effect cause"
    "firstInBeing cause effect"
    "\<forall> x y. firstInInquiry x y \<longrightarrow> \<not> firstInInquiry y x"
  shows "(firstInInquiry effect cause \<and> firstInBeing cause effect) \<and> \<not> (\<forall> x y. firstInBeing x y \<longrightarrow> firstInInquiry x y)"
  using assms by blast

lemma placing_each_exemplar_in_the_divine_mind_excludes_the_inference_to_a_second_set_of_self_subsisting_exemplars:
  fixes pattern :: "'form"
    and idea inDivineMind independent :: "'form \<Rightarrow> bool"
  assumes "idea pattern"
    "inDivineMind pattern"
    "\<forall> f. inDivineMind f \<longrightarrow> \<not> independent f"
  shows "(idea pattern \<and> \<not> independent pattern) \<and> \<not> (\<forall> f. idea f \<longrightarrow> independent f)"
  using assms by blast

lemma two_readers_can_recognize_both_interpretations_as_true_without_seeing_which_moses_intended:
  fixes one two :: "'reader"
    and first second :: "'reading"
    and seesTruth seesIntention :: "'reader \<Rightarrow> 'reading \<Rightarrow> bool"
  assumes "seesTruth one first \<and> seesTruth one second"
    "seesTruth two first \<and> seesTruth two second"
    "\<not> seesIntention one first \<and> \<not> seesIntention two second"
  shows "(seesTruth one second \<and> seesTruth two first) \<and> \<not> (\<forall> p r. seesTruth p r \<longrightarrow> seesIntention p r) \<and> \<not> (\<forall> r. seesTruth one r \<longrightarrow> seesTruth two r \<longrightarrow> seesIntention two r)"
  using assms by blast

lemma appropriating_a_true_teaching_and_leaving_a_superstition_can_be_required_by_one_rule_for_reading_another_tradition:
  fixes precept superstition :: "'teaching"
    and inherited sound apt receive :: "'teaching \<Rightarrow> bool"
  assumes "inherited precept \<and> inherited superstition"
    "sound precept \<and> apt precept"
    "\<not> sound superstition"
    "\<forall> t. receive t \<longleftrightarrow> sound t \<and> apt t"
  shows "(receive precept \<and> \<not> receive superstition) \<and> \<not> (\<forall> t. inherited t \<longrightarrow> receive t) \<and> \<not> (\<forall> t. inherited t \<longrightarrow> \<not> receive t)"
  using assms by blast

lemma the_sun_by_which_one_sees_can_enable_a_judgment_about_a_stone_without_being_the_object_of_that_judgment:
  fixes mind source :: "'knower"
    and stone :: "'content"
    and participates sees :: "'knower \<Rightarrow> 'knower \<Rightarrow> bool"
    and perceives learnsUnder :: "'knower \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "participates mind source"
    "perceives mind stone"
    "\<forall> x l f. participates x l \<longrightarrow> perceives x f \<longrightarrow> learnsUnder x f"
    "\<not> sees mind source"
  shows "(learnsUnder mind stone \<and> \<not> sees mind source) \<and> \<not> (\<forall> x f. learnsUnder x f \<longrightarrow> sees x source)"
  proof -
  note h = a_participated_light_can_ground_knowledge_without_vision_of_its_source[where mind=mind and divineLight=source and nature=stone and participates=participates and sees=sees and perceives=perceives and learnsUnder=learnsUnder, OF assms]
  show ?thesis using h by blast
qed

lemma the_psalms_impress_of_light_can_be_common_to_two_inquirers_before_one_of_them_has_learned_a_particular_fact:
  fixes observer novice :: "'mind"
    and light observedSpecies knowsKind :: "'mind \<Rightarrow> bool"
  assumes "light observer \<and> light novice"
    "observedSpecies observer \<and> \<not> observedSpecies novice"
    "\<forall> x. knowsKind x \<longleftrightarrow> light x \<and> observedSpecies x"
  shows "(knowsKind observer \<and> \<not> knowsKind novice) \<and> \<not> (\<forall> x. light x \<longrightarrow> knowsKind x)"
  using assms by blast

lemma believing_all_temporal_things_to_have_eternal_reasons_does_not_determine_the_number_of_animal_kinds:
  fixes first second :: "'inventory"
    and conforms :: "'inventory \<Rightarrow> bool"
    and kinds :: "'inventory \<Rightarrow> nat"
  assumes "conforms first \<and> conforms second"
    "kinds first \<noteq> kinds second"
  shows "\<not> (\<exists> n. \<forall> i. conforms i \<longrightarrow> kinds i = n) \<and> first \<noteq> second"
  using assms by metis

lemma the_capacity_for_direct_sight_of_an_eternal_reason_places_a_purity_condition_on_that_mode_of_knowledge:
  fixes learner :: "'mind"
    and creation exemplar :: "'object"
    and assent vision :: "'mode"
    and knows :: "'mind \<Rightarrow> 'object \<Rightarrow> 'mode \<Rightarrow> bool"
    and pure :: "'mind \<Rightarrow> bool"
  assumes "knows learner creation assent"
    "\<not> pure learner"
    "\<forall> m. knows m exemplar vision \<longrightarrow> pure m"
  shows "\<not> knows learner exemplar vision \<and> \<not> (creation = exemplar \<and> assent = vision) \<and> \<not> (\<forall> m t s. knows m t s \<longrightarrow> pure m)"
  proof -
  note h = the_counterexample_to_undifferentiated_knowledge_leaves_open_a_purity_condition_for_its_specified_object_and_mode[where impure=learner and ordinary=creation and highest=exemplar and natural=assent and vision=vision and knows=knows and pure=pure, OF assms]
  show ?thesis using h assms by blast
qed

end
