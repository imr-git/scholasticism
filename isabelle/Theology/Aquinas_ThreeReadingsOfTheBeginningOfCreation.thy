theory Aquinas_ThreeReadingsOfTheBeginningOfCreation
  imports Aquinas_TheWorldsBeginningAsAnArticleOfFaith
begin

lemma denying_temporal_measure_excludes_an_origin_with_time_only_if_measuring_and_beginning_with_are_equated:
  fixes production :: "'kind"
    and measuredInTime beginsWithTime :: "'kind \<Rightarrow> bool"
  assumes "\<not> measuredInTime production"
    "\<forall> x. beginsWithTime x \<longrightarrow> measuredInTime x"
  shows "\<not> beginsWithTime production \<and> \<not> (beginsWithTime production \<and> \<not> measuredInTime production)"
  using assms by blast

lemma requiring_an_earlier_phase_in_every_coming_to_be_rules_out_a_creation_at_the_first_boundary:
  fixes start :: "'kind"
    and produced earlierPhase :: "'kind \<Rightarrow> bool"
  assumes "\<not> earlierPhase start"
    "\<forall> t. produced t \<longrightarrow> earlierPhase t"
  shows "\<not> produced start \<and> \<not> (produced start \<and> \<not> earlierPhase start)"
  using assms by blast

lemma the_divisibility_of_a_duration_excludes_identifying_the_whole_with_its_indivisible_start:
  fixes interval firstInstant :: "'kind"
    and divisible :: "'kind \<Rightarrow> bool"
  assumes "divisible interval"
    "\<not> divisible firstInstant"
  shows "interval \<noteq> firstInstant \<and> ((interval = firstInstant) \<longrightarrow> False)"
  using assms by metis

lemma the_independent_opening_sentence_in_genesis_supplies_a_creator_without_itself_listing_the_four_first_creatures:
  fixes heavens earth beginning :: "'kind"
    and god :: "'person"
    and createsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and created :: "'kind \<Rightarrow> bool"
  assumes "createsAt god heavens beginning \<and> createsAt god earth beginning"
    "\<forall> a x t. createsAt a x t \<longrightarrow> created x"
  shows "(created heavens \<and> created earth) \<and> (\<exists> a t. createsAt a heavens t \<and> createsAt a earth t)"
  using assms by blast

lemma an_opening_scene_that_mentions_water_without_reporting_its_origin_does_not_by_itself_list_the_whole_order_of_creation:
  fixes water :: "'kind"
    and presentInOpening originReported creature :: "'kind \<Rightarrow> bool"
  assumes "presentInOpening water \<and> \<not> originReported water"
    "creature water"
  shows "(creature water \<and> presentInOpening water) \<and> \<not> (\<forall> x. presentInOpening x \<longrightarrow> originReported x)"
  using assms by blast

lemma three_readings_of_genesis_answer_different_errors_about_time_the_exemplar_and_created_mediation:
  fixes temporal inWord firstOfAll eternalWorld dualPrinciples priorMediators :: "'kind"
    and counters :: "'kind \<Rightarrow> 'kind"
    and possibleReading :: "'kind \<Rightarrow> bool"
  assumes "(counters temporal = eternalWorld \<and> counters inWord = dualPrinciples) \<and> counters firstOfAll = priorMediators"
    "(eternalWorld \<noteq> dualPrinciples \<and> eternalWorld \<noteq> priorMediators) \<and> dualPrinciples \<noteq> priorMediators"
    "possibleReading temporal \<and> possibleReading inWord \<and> possibleReading firstOfAll"
  shows "((temporal \<noteq> inWord \<and> temporal \<noteq> firstOfAll) \<and> inWord \<noteq> firstOfAll) \<and> (possibleReading temporal \<and> possibleReading inWord \<and> possibleReading firstOfAll)"
  using assms by metis

lemma one_exemplar_for_every_created_nature_excludes_two_exclusive_created_domains:
  fixes word :: "'person"
    and allegedNature :: "'kind"
    and creature :: "'kind \<Rightarrow> bool"
    and hasExemplar :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and assignedToOther :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. creature x \<longrightarrow> hasExemplar x word"
    "creature allegedNature"
    "assignedToOther allegedNature"
  shows "(assignedToOther allegedNature \<and> hasExemplar allegedNature word) \<and> \<not> (\<forall> x. assignedToOther x \<longrightarrow> \<not> hasExemplar x word)"
  using assms by blast

lemma the_shared_beginning_of_angel_and_matter_excludes_the_earlier_time_required_by_the_proposed_mediation:
  fixes heaven matter time angel :: "'person"
    and starts :: "'person \<Rightarrow> nat"
    and nobler :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "(starts heaven = starts matter \<and> starts time = starts matter) \<and> starts angel = starts matter"
    "nobler angel matter"
  shows "(nobler angel matter \<and> \<not> (starts angel < starts matter)) \<and> (starts heaven = starts angel \<and> starts time = starts angel)"
  using priority_in_dignity_need_not_be_priority_in_time[where angel=angel and matter=matter and beginsAt=starts and nobler=nobler] assms by metis

lemma priority_to_all_ages_alone_does_not_establish_priority_to_every_proposed_created_mediator:
  fixes mediator :: "'kind"
    and age outsideFirstGroup earlierThan :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. age x \<longrightarrow> outsideFirstGroup x"
    "\<forall> x. age x \<longrightarrow> earlierThan x"
    "outsideFirstGroup mediator \<and> \<not> age mediator"
    "\<not> earlierThan mediator"
  shows "((\<forall> x. outsideFirstGroup x \<longrightarrow> earlierThan x) \<longrightarrow> (\<forall> x. age x \<longrightarrow> earlierThan x)) \<and> ((\<forall> x. age x \<longrightarrow> earlierThan x) \<and> \<not> (\<forall> x. outsideFirstGroup x \<longrightarrow> earlierThan x))"
  using assms by blast

lemma sharing_times_origin_does_not_make_a_substances_production_measured_by_an_existing_interval:
  fixes world time :: "'kind"
    and beginsAt :: "'kind \<Rightarrow> nat"
    and measuredByInterval :: "'kind \<Rightarrow> bool"
  assumes "beginsAt world = beginsAt time"
    "\<not> measuredByInterval world"
  shows "(beginsAt world = beginsAt time \<and> \<not> measuredByInterval world) \<and> \<not> (\<forall> x. beginsAt x = beginsAt time \<longrightarrow> measuredByInterval x)"
  using assms by blast

lemma an_earlier_stage_is_required_for_a_motion_but_need_not_exist_for_creation_without_a_transition:
  fixes creation :: "'kind"
    and motion endOfMotion earlierProcess produced :: "'kind \<Rightarrow> bool"
  assumes "produced creation"
    "\<not> motion creation \<and> \<not> endOfMotion creation"
    "\<forall> x. earlierProcess x \<longrightarrow> motion x \<or> endOfMotion x"
  shows "(produced creation \<and> \<not> earlierProcess creation) \<and> \<not> (\<forall> x. produced x \<longrightarrow> earlierProcess x)"
  using assms by blast

lemma a_duration_can_begin_at_a_boundary_while_extending_beyond_that_boundary:
  fixes first later :: "'kind"
    and liesInDuration :: "'kind \<Rightarrow> bool"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "liesInDuration first \<and> liesInDuration later"
    "before first later"
    "\<forall> x. \<not> before x x"
  shows "(liesInDuration first \<and> (\<exists> x. liesInDuration x \<and> x \<noteq> first)) \<and> \<not> (\<forall> x. liesInDuration x \<longrightarrow> x = first)"
  using assms by metis

end
