theory Aquinas_NaturalInclinationSensibleAppetiteAndTheWill
  imports Aquinas_TheObjectAndTheMediumOfMorningAndEveningKnowledge Lombard_Created_Vestige_Arguments
begin

lemma placing_wish_in_the_human_calculative_power_excludes_angelic_will_only_if_wishing_always_requires_discourse:
  fixes angel human :: "'person"
    and discursive wishes :: "'person \<Rightarrow> bool"
  assumes "discursive human \<and> wishes human"
    "\<not> discursive angel"
    "\<forall> x. wishes x \<longrightarrow> discursive x"
  shows "\<not> wishes angel \<and> angel \<noteq> human"
  using assms by metis

lemma perfect_possession_precludes_appetite_only_under_a_definition_that_restricts_every_act_of_appetite_to_an_absent_good:
  fixes willed possessed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> g. willed g \<longrightarrow> possessed g"
    "\<forall> g. willed g \<longrightarrow> \<not> possessed g"
  shows "\<not> (\<exists> g. willed g)"
  using assms by blast

lemma a_moved_mover_could_not_be_in_an_incorporeal_subject_if_every_movement_of_willing_were_a_bodily_change:
  fixes angel :: "'person"
    and wills movedByGood bodilyChange :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. wills x \<longrightarrow> movedByGood x"
    "\<forall> x. movedByGood x \<longrightarrow> bodilyChange x"
    "\<not> bodilyChange angel"
  shows "\<not> wills angel \<and> \<not> movedByGood angel"
  using assms by blast

lemma augustines_three_related_faculties_can_belong_to_one_mind_while_the_transfer_to_an_angel_uses_a_separate_premise_about_the_image:
  fixes memory intellect will :: "'kind"
    and human angel :: "'person"
    and god :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and objectOf :: "'kind \<Rightarrow> 'kind"
    and capable image hasWill :: "'person \<Rightarrow> bool"
  assumes "memory \<noteq> intellect"
    "bearer memory = human \<and> bearer intellect = human \<and> bearer will = human"
    "objectOf memory = god \<and> objectOf intellect = god \<and> objectOf will = god"
    "capable angel"
    "\<forall> x. capable x \<longrightarrow> image x"
    "\<forall> x. image x \<longrightarrow> hasWill x"
  shows "(bearer will = human \<and> \<not> (\<forall> f g. objectOf f = objectOf g \<longrightarrow> f = g)) \<and> hasWill angel"
  using the_powers_by_which_one_mind_remembers_contemplates_and_loves_can_reach_one_divine_object[where memory=memory and intellect=intellect and will=will and mind=human and god=god and bearer=bearer and object=objectOf] assms by blast

lemma a_plant_a_sensing_animal_and_an_intellect_differ_in_how_the_good_toward_which_they_tend_is_apprehended:
  fixes plant animal angel :: "'person"
    and inclined apprehends understandsGood :: "'person \<Rightarrow> bool"
  assumes "inclined plant \<and> \<not> apprehends plant"
    "apprehends animal \<and> \<not> understandsGood animal"
    "understandsGood angel"
    "\<forall> x. understandsGood x \<longrightarrow> apprehends x"
  shows "(plant \<noteq> animal \<and> animal \<noteq> angel \<and> plant \<noteq> angel) \<and> \<not> (\<forall> x. apprehends x \<longrightarrow> understandsGood x)"
  using assms by metis

lemma the_universal_account_of_good_can_range_over_distinct_desirable_objects_without_requiring_an_actually_exercised_choice_of_every_good:
  fixes angel :: "'person"
    and first second :: "'kind"
    and angelic knowsUniversal inclined hasWill :: "'person \<Rightarrow> bool"
    and good chosen :: "'kind \<Rightarrow> bool"
  assumes "angelic angel"
    "\<forall> x. angelic x \<longrightarrow> knowsUniversal x"
    "\<forall> x. knowsUniversal x \<longrightarrow> inclined x"
    "\<forall> x. inclined x \<longrightarrow> hasWill x"
    "good first \<and> chosen first \<and> good second \<and> \<not> chosen second"
  shows "hasWill angel \<and> first \<noteq> second \<and> \<not> (\<forall> x. good x \<longrightarrow> chosen x)"
  using intellectual_appetite_in_angels[where angel=angelic and knowsUniversal=knowsUniversal and inclinedToUniversal=inclined and hasWill=hasWill] assms by metis

lemma two_modes_of_reaching_the_same_universal_good_need_not_correspond_to_two_different_kinds_of_appetite:
  fixes human angel :: "'person"
    and route objectOf appetiteKind :: "'person \<Rightarrow> 'kind"
  assumes "route human \<noteq> route angel"
    "objectOf human = objectOf angel"
    "\<forall> x y. objectOf x = objectOf y \<longrightarrow> appetiteKind x = appetiteKind y"
  shows "appetiteKind human = appetiteKind angel \<and> \<not> (\<forall> x y. route x \<noteq> route y \<longrightarrow> appetiteKind x \<noteq> appetiteKind y)"
  using assms by blast

lemma the_source_of_a_name_does_not_fix_its_whole_extension_for_either_a_stone_or_an_appetitive_power:
  fixes obstacle :: "'person"
    and possessed :: "'kind"
    and hurts stone :: "'person \<Rightarrow> bool"
    and appetitive absent :: "'kind \<Rightarrow> bool"
  assumes "hurts obstacle \<and> \<not> stone obstacle"
    "appetitive possessed \<and> \<not> absent possessed"
  shows "\<not> (\<forall> x. hurts x \<longleftrightarrow> stone x) \<and> \<not> (\<forall> x. appetitive x \<longrightarrow> absent x)"
  using something_that_hurts_a_foot_without_being_a_stone_disproves_the_proposed_equivalence_of_meaning[where obstacle=obstacle and hurtsFoot=hurts and stone=stone] assms by blast

lemma the_exercise_of_will_can_be_called_motion_even_when_its_immanent_end_is_already_attained:
  fixes willing building :: "'kind"
    and motion attained :: "'kind \<Rightarrow> bool"
  assumes "motion willing \<and> attained willing"
    "motion building \<and> \<not> attained building"
  shows "willing \<noteq> building \<and> \<not> (\<forall> x. motion x \<longrightarrow> \<not> attained x)"
  using a_complete_exercise_called_movement_need_not_be_a_process_still_awaiting_its_end[where understanding=willing and building=building and calledMotion=motion and attained=attained] assms by blast

end
