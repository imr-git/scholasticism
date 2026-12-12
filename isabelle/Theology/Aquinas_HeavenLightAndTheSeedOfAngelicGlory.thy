theory Aquinas_HeavenLightAndTheSeedOfAngelicGlory
  imports Aquinas_ThreeConversionsAndTheFirstMotionTowardGrace Angelic_Nature_And_Fault
begin

lemma the_later_light_excludes_grace_at_the_first_stage_only_when_light_in_this_argument_means_already_possessed_grace:
  fixes origin formation :: "'kind"
    and nature grace :: "'person"
    and has :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "has origin nature"
    "\<not> has origin grace"
    "has formation grace"
  shows "(nature \<noteq> grace \<and> origin \<noteq> formation) \<and> \<not> (\<forall> t. has t nature \<longrightarrow> has t grace)"
  using the_creation_called_heaven_can_precede_the_formation_called_light[where first=origin and later=formation and nature=nature and adherence=grace and has=has, OF assms] assms(1,2) by blast

lemma a_fallen_angel_rules_out_initial_grace_only_if_a_graced_inclination_settles_every_subsequent_choice:
  fixes fallen :: "'person"
    and angel falls initialGrace inclined :: "'person \<Rightarrow> bool"
  assumes "angel fallen \<and> falls fallen"
    "\<forall> p. initialGrace p \<longrightarrow> inclined p"
    "\<forall> p. inclined p \<longrightarrow> \<not> falls p"
  shows "\<not> initialGrace fallen \<and> \<not> (\<forall> p. angel p \<longrightarrow> initialGrace p)"
  using assms by blast

lemma a_middle_term_cannot_arrive_at_creation_if_the_ordering_of_nature_grace_and_glory_must_be_strict_in_time:
  fixes nature grace glory :: "'kind"
    and dependsOn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and date :: "'kind \<Rightarrow> nat"
  assumes "dependsOn grace nature \<and> dependsOn glory grace"
    "\<forall> x y. dependsOn x y \<longrightarrow> date y < date x"
  shows "date nature < date grace \<and> date nature < date glory"
  using assms by (meson less_trans)

lemma the_good_will_with_which_the_holy_angels_were_created_receives_its_origin_from_the_giver_of_their_nature:
  fixes god holy :: "'person"
    and creates bestowsGrace causesGoodWill :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and adheres :: "'person \<Rightarrow> bool"
  assumes "creates god holy"
    "bestowsGrace god holy"
    "adheres holy"
    "\<forall> p q. bestowsGrace p q \<longrightarrow> adheres q \<longrightarrow> causesGoodWill p q"
  shows "(creates god holy \<and> causesGoodWill god holy) \<and> (adheres holy \<and> bestowsGrace god holy)"
  using assms by blast

lemma augustines_two_accounts_of_the_fallen_do_not_make_initial_inequality_of_grace_a_necessary_consequence_of_their_different_ends:
  fixes holy fallen :: "'person"
    and degree :: "'person \<Rightarrow> nat"
    and perseveres laterHelp :: "'person \<Rightarrow> bool"
  assumes "degree holy = degree fallen"
    "perseveres holy \<and> \<not> perseveres fallen"
    "laterHelp holy"
  shows "(degree holy = degree fallen \<and> laterHelp holy) \<and> \<not> (\<forall> x y. perseveres x \<longrightarrow> \<not> perseveres y \<longrightarrow> degree x \<noteq> degree y)"
  using assms by blast

lemma the_seed_analogy_places_the_principle_of_beatitude_at_the_origin_without_putting_its_completed_effect_there:
  fixes angel :: "'person"
    and grace glory :: "'kind"
    and seed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and intended initiallyGiven :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intended angel glory"
    "seed grace glory"
    "\<forall> x p e. intended x e \<longrightarrow> seed p e \<longrightarrow> initiallyGiven x p"
    "\<not> initiallyGiven angel glory"
  shows "(initiallyGiven angel grace \<and> \<not> initiallyGiven angel glory) \<and> grace \<noteq> glory"
  using grace_at_creation_on_the_analogy_of_a_seed[where angel=angel and glory=glory and grace=grace and seedOf=seed and intended=intended and initiallyGiven=initiallyGiven, OF assms(1,2,3)] assms(4) by metis

lemma the_better_attested_hypothesis_and_the_more_common_hypothesis_can_be_different_while_the_actual_choice_of_the_creator_remains_contingent:
  fixes naturalOnly initiallyGraced :: "'kind"
    and attestation circulation :: "'kind \<Rightarrow> nat"
    and grantsAtOrigin :: "'kind \<Rightarrow> bool"
  assumes "attestation naturalOnly < attestation initiallyGraced"
    "circulation initiallyGraced < circulation naturalOnly"
    "\<not> grantsAtOrigin naturalOnly \<and> grantsAtOrigin initiallyGraced"
  shows "naturalOnly \<noteq> initiallyGraced \<and> \<not> (\<forall> x y. attestation x < attestation y \<longrightarrow> circulation x < circulation y) \<and> (\<not> grantsAtOrigin naturalOnly \<and> grantsAtOrigin initiallyGraced)"
  using assms by (meson less_asym)

lemma the_formation_in_glory_and_the_formation_in_grace_have_different_relations_to_the_beginning_even_with_the_same_dependency_on_a_created_nature:
  fixes nature grace glory :: "'kind"
    and presupposes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and date :: "'kind \<Rightarrow> nat"
  assumes "presupposes grace nature \<and> presupposes glory nature"
    "date nature = date grace"
    "date nature < date glory"
  shows "(date grace < date glory \<and> grace \<noteq> glory) \<and> \<not> (\<forall> x y. presupposes x y \<longrightarrow> date y < date x)"
  using assms by (metis less_irrefl)

lemma a_graced_inclination_acting_after_the_mode_of_a_free_power_does_not_remove_the_option_of_leaving_the_gift_unused:
  fixes angel :: "'person"
    and use neglect :: "'kind"
    and graced inclined :: "'person \<Rightarrow> bool"
    and available exercises :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "graced angel"
    "\<forall> x. graced x \<longrightarrow> inclined x"
    "available angel use \<and> available angel neglect"
    "exercises angel use \<and> \<not> exercises angel neglect"
  shows "(graced angel \<and> inclined angel) \<and> (\<exists> k. available angel k \<and> exercises angel k) \<and> \<not> (\<forall> p k. inclined p \<longrightarrow> available p k \<longrightarrow> exercises p k)"
  using assms by blast

lemma a_graced_first_good_operation_cannot_itself_supply_the_habit_which_is_already_its_principle:
  fixes habit action glory :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "prior habit action"
    "prior action glory"
    "\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
    "\<forall> x. \<not> prior x x"
  shows "prior habit glory \<and> \<not> prior action habit"
  using assms by blast

end
