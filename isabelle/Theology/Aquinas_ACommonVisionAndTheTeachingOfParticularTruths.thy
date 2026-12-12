theory Aquinas_ACommonVisionAndTheTeachingOfParticularTruths
  imports Aquinas_ThreeGradesOfMiracleAndTheMeasureOfCreatedPower
begin

lemma jeremiahs_promise_of_universal_knowledge_does_not_exclude_one_blessed_person_teaching_another_about_a_different_object:
  fixes master pupil :: "'person"
    and lord work :: "'object"
    and knows :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "\<forall> p. knows p lord"
    "knows master work \<and> \<not> knows pupil work"
  shows "work \<noteq> lord \<and> (\<exists> t. knows master t \<and> \<not> knows pupil t) \<and> \<not> (\<forall> t. knows master t \<longrightarrow> knows pupil t)"
  using assms by metis

lemma reserving_the_three_gifts_of_light_to_god_only_excludes_angelic_teaching_if_teaching_must_bestow_one_of_the_gifts:
  fixes god angel :: "'agent"
    and gives :: "'agent \<Rightarrow> 'gift \<Rightarrow> bool"
    and teaches :: "'agent \<Rightarrow> bool"
  assumes "\<forall> a g. gives a g \<longrightarrow> a = god"
    "\<forall> a. teaches a \<longrightarrow> (\<exists> g. gives a g)"
    "angel \<noteq> god"
  shows "\<not> teaches angel \<and> (\<forall> a. teaches a \<longrightarrow> a = god)"
  using assms by blast

lemma the_immediate_formation_of_the_mind_as_an_image_does_not_exclude_a_teacher_presenting_a_truth_to_that_mind:
  fixes god mind teacher :: "'being"
    and forms instructs :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "forms god mind"
    "\<forall> x. forms x mind \<longrightarrow> x = god"
    "instructs teacher mind"
    "teacher \<noteq> god"
  shows "(forms god mind \<and> instructs teacher mind \<and> \<not> forms teacher mind) \<and> \<not> (\<forall> x p. instructs x p \<longrightarrow> forms x p)"
  using assms by blast

lemma the_second_hierarchys_purification_illumination_and_perfection_by_the_first_provide_another_instructed_angel:
  fixes higher lower :: "'angel"
    and first middle :: "'angel \<Rightarrow> bool"
    and purifies enlightens perfects :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "first higher \<and> middle lower"
    "\<forall> a. first a \<longrightarrow> \<not> middle a"
    "purifies higher lower \<and> enlightens higher lower \<and> perfects higher lower"
  shows "higher \<noteq> lower \<and> (\<exists> a b. a \<noteq> b \<and> enlightens a b) \<and> (purifies higher lower \<and> perfects higher lower)"
  using assms by metis

lemma a_minister_who_reveals_a_formerly_hidden_dispensation_need_not_be_the_origin_of_the_mystery_revealed:
  fixes god minister learner :: "'being"
    and mystery :: "'truth"
    and originates knows :: "'being \<Rightarrow> 'truth \<Rightarrow> bool"
    and discloses :: "'being \<Rightarrow> 'being \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "originates god mystery"
    "\<forall> a. originates a mystery \<longrightarrow> a = god"
    "knows minister mystery \<and> discloses minister learner mystery"
    "\<forall> a b t. knows a t \<longrightarrow> discloses a b t \<longrightarrow> knows b t"
    "minister \<noteq> god"
  shows "(knows learner mystery \<and> \<not> originates minister mystery) \<and> originates god mystery"
  using assms by blast

lemma a_higher_teacher_can_adapt_the_account_for_a_lesser_intellect_while_the_recipient_gains_power_to_understand_it:
  fixes teacher pupil :: "'angel"
    and lesson :: "'truth"
    and turns strengthens :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
    and divides :: "'angel \<Rightarrow> 'truth \<Rightarrow> bool"
    and suited receives :: "'truth \<Rightarrow> 'angel \<Rightarrow> bool"
    and understands :: "'angel \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "turns teacher pupil"
    "\<forall> a b. turns a b \<longrightarrow> strengthens a b"
    "divides teacher lesson"
    "\<forall> t. divides teacher t \<longrightarrow> suited t pupil"
    "receives lesson pupil"
    "\<forall> t p. suited t p \<longrightarrow> receives t p \<longrightarrow> understands p t"
  shows "strengthens teacher pupil \<and> understands pupil lesson"
  using illumination_adapts_a_universal_truth_to_a_lesser_recipient[where higher=teacher and lower=pupil and teaching=lesson and distinguishes=divides and adaptedTo=suited and receives=receives and canUnderstand=understands, OF assms(3,4,5,6)] assms(1,2) by blast

lemma cajetans_teacher_and_learner_form_corresponding_concepts_of_one_thing_while_only_the_learners_concept_is_new_to_the_learner:
  fixes teacher learner :: "'agent"
    and taught learned :: "'concept"
    and bearer :: "'concept \<Rightarrow> 'agent"
    and about :: "'concept \<Rightarrow> 'object"
  assumes "bearer taught = teacher \<and> bearer learned = learner"
    "teacher \<noteq> learner"
    "about taught = about learned"
  shows "taught \<noteq> learned \<and> about taught = about learned \<and> \<not> (\<forall> p q. about p = about q \<longrightarrow> p = q)"
  using assms by metis

lemma immediate_vision_of_the_same_divine_essence_does_not_give_created_knowers_an_exhaustive_knowledge_of_every_possible_effect:
  fixes higher lower :: "'angel"
    and created comprehends seesEssence :: "'angel \<Rightarrow> bool"
    and possible :: "'effect \<Rightarrow> bool"
    and known :: "'angel \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "seesEssence higher \<and> seesEssence lower"
    "created lower"
    "\<forall> a. (\<forall> e. possible e \<longrightarrow> known a e) \<longrightarrow> comprehends a"
    "\<forall> a. created a \<longrightarrow> \<not> comprehends a"
  shows "(seesEssence higher \<and> seesEssence lower) \<and> (\<exists> e. possible e \<and> \<not> known lower e)"
  using all_possible_effects_would_comprehend_power[where created=created and comprehends=comprehends and possibleEffect=possible and seen=known, OF assms(3,4)] assms(1,2) by blast

lemma strengthening_a_received_light_and_showing_a_truth_that_concerns_grace_do_not_confer_grace_on_the_learner:
  fixes god teacher pupil :: "'agent"
    and aboutGrace :: "'truth"
    and teaches :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'truth \<Rightarrow> bool"
    and grantsLight :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and knows :: "'agent \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "teaches teacher pupil aboutGrace"
    "\<forall> a b t. teaches a b t \<longrightarrow> knows b t"
    "\<forall> a p. grantsLight a p \<longrightarrow> a = god"
    "teacher \<noteq> god"
  shows "(knows pupil aboutGrace \<and> \<not> grantsLight teacher pupil) \<and> \<not> (\<forall> a b t. teaches a b t \<longrightarrow> grantsLight a b)"
  using assms by blast

lemma a_disposition_for_adhering_to_truth_can_come_through_a_created_teacher_while_the_exemplar_and_ultimate_end_remain_divine:
  fixes god teacher mind :: "'being"
    and prepares exemplar completes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "prepares teacher mind"
    "\<forall> a. exemplar a mind \<longrightarrow> a = god"
    "\<forall> a. completes a mind \<longrightarrow> a = god"
    "teacher \<noteq> god"
  shows "(prepares teacher mind \<and> \<not> exemplar teacher mind \<and> \<not> completes teacher mind) \<and> \<not> (\<forall> a. prepares a mind \<longrightarrow> completes a mind)"
  using assms by blast

end
