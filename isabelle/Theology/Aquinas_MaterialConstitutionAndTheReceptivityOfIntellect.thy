theory Aquinas_MaterialConstitutionAndTheReceptivityOfIntellect
  imports Aquinas_TheInnerPersonTheCompositeAndTheDefinitionOfHumanity Lombard_Image_Soul_And_Paradise_Arguments
begin

lemma the_inference_from_an_intellectual_capacity_to_prime_matter_requires_a_common_material_recipient_for_every_potency:
  fixes soul matter :: "'kind"
    and potential :: "'kind \<Rightarrow> bool"
    and shares constituent :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "potential soul"
    "\<forall> x. potential x \<longrightarrow> shares x matter"
    "\<forall> x. shares x matter \<longrightarrow> constituent matter x"
  shows "shares soul matter \<and> constituent matter soul"
  using assms by blast

lemma a_change_from_ignorance_to_knowledge_implies_material_constitution_only_if_both_underlying_and_changing_are_marks_exclusive_to_matter:
  fixes soul :: "'kind"
    and learns subject changes material :: "'kind \<Rightarrow> bool"
  assumes "learns soul"
    "\<forall> x. learns x \<longrightarrow> subject x \<and> changes x"
    "\<forall> x. subject x \<longrightarrow> changes x \<longrightarrow> material x"
  shows "(subject soul \<and> changes soul) \<and> material soul"
  using assms by blast

lemma existence_from_a_creator_implies_matter_if_every_immaterial_thing_is_uncaused_in_absolutely_every_respect:
  fixes soul :: "'kind"
    and created caused material :: "'kind \<Rightarrow> bool"
  assumes "created soul"
    "\<forall> x. created x \<longrightarrow> caused x"
    "\<forall> x. \<not> material x \<longrightarrow> \<not> caused x"
  shows "caused soul \<and> material soul"
  using assms by blast

lemma reserving_pure_act_to_god_would_imply_matter_in_a_created_soul_if_every_immaterial_form_were_pure_act:
  fixes god soul :: "'kind"
    and material pure :: "'kind \<Rightarrow> bool"
  assumes "soul \<noteq> god"
    "\<forall> x. pure x \<longrightarrow> x = god"
    "\<forall> x. \<not> material x \<longrightarrow> pure x"
  shows "\<not> pure soul \<and> material soul"
  using assms by blast

lemma excluding_a_body_and_an_irrational_soul_as_preexisting_material_sources_does_not_exclude_a_formable_principle_prior_only_in_origin:
  fixes body bruteSoul formable :: "'kind"
    and priorInTime priorInOrigin proposedSource :: "'kind \<Rightarrow> bool"
  assumes "priorInTime body \<and> priorInTime bruteSoul"
    "\<forall> x. priorInTime x \<longrightarrow> \<not> proposedSource x"
    "proposedSource formable \<and> priorInOrigin formable"
  shows "(\<not> proposedSource body \<and> \<not> proposedSource bruteSoul) \<and> (priorInOrigin formable \<and> \<not> priorInTime formable) \<and> \<not> (\<forall> x. proposedSource x \<longrightarrow> priorInTime x)"
  using assms by blast

lemma if_a_composite_animates_only_through_one_constituent_then_that_constituent_is_the_first_principle_of_animation:
  fixes compound part :: "'kind"
    and first :: "'kind \<Rightarrow> bool"
  assumes "part \<noteq> compound"
    "first part"
    "\<forall> x y. first x \<longrightarrow> first y \<longrightarrow> x = y"
  shows "\<not> first compound \<and> (\<exists> x. first x \<and> x \<noteq> compound)"
  using assms by blast

lemma grasping_stone_as_stone_tests_the_mode_of_reception_of_its_form_in_the_human_intellect:
  fixes intellect :: "'person"
    and stone :: "'kind"
    and universal individual :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intrinsicMatter :: "'person \<Rightarrow> bool"
  assumes "universal intellect stone"
    "\<forall> x f. universal x f \<longrightarrow> \<not> individual x f"
    "\<forall> x f. intrinsicMatter x \<longrightarrow> universal x f \<longrightarrow> individual x f"
  shows "(universal intellect stone \<and> \<not> individual intellect stone) \<and> \<not> intrinsicMatter intellect"
  using the_universal_object_of_an_intellectual_act_excludes_material_reception_under_the_rule_about_individuation[where mind=intellect and form=stone and understandsUniversally=universal and receivesAsIndividual=individual and intrinsicMatter=intrinsicMatter, OF assms] .

lemma one_active_source_of_distinct_acts_does_not_require_one_receptive_subject_adequate_to_every_act:
  fixes matter intellect :: "'person"
    and oneForm universalForm :: "'kind"
    and gives :: "'kind \<Rightarrow> bool"
    and receives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "gives oneForm \<and> gives universalForm"
    "receives matter oneForm \<and> \<not> receives matter universalForm"
    "receives intellect universalForm \<and> \<not> receives intellect oneForm"
    "\<forall> x. x = matter \<or> x = intellect"
  shows "(matter \<noteq> intellect \<and> gives oneForm \<and> gives universalForm) \<and> \<not> (\<exists> x. receives x oneForm \<and> receives x universalForm)"
  using assms by metis

lemma learning_changes_the_actual_knowledge_of_a_subject_without_changing_the_individual_that_knows:
  fixes before after :: "'kind"
    and knower :: "'kind \<Rightarrow> 'person"
    and knows :: "'kind \<Rightarrow> bool"
  assumes "knower before = knower after"
    "\<not> knows before \<and> knows after"
  shows "(before \<noteq> after \<and> knower before = knower after) \<and> \<not> (\<forall> x y. \<not> knows x \<longrightarrow> knows y \<longrightarrow> knower x \<noteq> knower y)"
  using assms by metis

lemma a_form_created_without_an_underlying_subject_has_a_cause_of_existence_without_a_cause_transmuting_matter_to_its_form:
  fixes soul :: "'kind"
    and created givenBeing transformed subjectOfChange :: "'kind \<Rightarrow> bool"
  assumes "created soul"
    "\<forall> x. created x \<longrightarrow> givenBeing x"
    "\<not> subjectOfChange soul"
    "\<forall> x. transformed x \<longrightarrow> subjectOfChange x"
  shows "(givenBeing soul \<and> \<not> transformed soul) \<and> \<not> (\<forall> x. givenBeing x \<longrightarrow> transformed x)"
  using assms by blast

lemma a_created_immaterial_soul_can_receive_being_without_being_pure_act_or_identical_to_god:
  fixes soul god :: "'kind"
    and essence existence :: "'kind \<Rightarrow> 'kind"
    and immaterial receives pure receptive potential :: "'kind \<Rightarrow> bool"
  assumes "immaterial soul \<and> essence soul \<noteq> existence soul"
    "essence god \<noteq> existence god \<longrightarrow> receptive (essence god)"
    "\<forall> e. receptive e \<longrightarrow> potential e"
    "\<not> potential (essence god)"
    "\<forall> x. essence x \<noteq> existence x \<longrightarrow> receives x"
    "\<forall> x. pure x \<longrightarrow> \<not> receives x"
  shows "(immaterial soul \<and> receives soul \<and> \<not> pure soul) \<and> soul \<noteq> god"
  proof -
  note h = a_subsistent_form_can_be_immaterial_yet_receptive_with_respect_to_its_own_act_of_being[where angel=soul and god=god and essence=essence and existence=existence and withoutMatter=immaterial and receivesBeing=receives and pureAct=pure and receptive=receptive and potential=potential, OF assms]
  show ?thesis using h by blast
qed

lemma the_priority_of_voice_in_a_sung_phrase_does_not_place_an_unformed_voice_before_the_song_in_time:
  fixes voice song :: "'kind"
    and fromVoice :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and sounds :: "'kind \<Rightarrow> nat"
  assumes "fromVoice song voice"
    "\<not> fromVoice voice song"
    "sounds voice = sounds song"
  shows "(voice \<noteq> song \<and> sounds voice = sounds song) \<and> \<not> (\<forall> x y. fromVoice y x \<longrightarrow> sounds x < sounds y)"
  using origin_from_a_material_element_does_not_require_an_earlier_time_than_the_formed_thing[where material=voice and formed=song and fromMaterial=fromVoice and made=sounds, OF assms] .

lemma the_two_exclusions_in_the_scholastic_formulation_jointly_distinguish_the_souls_creation_from_the_bodys_formation_out_of_clay:
  fixes god :: "'person"
    and earth divineSubstance body soul :: "'kind"
    and makes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and material :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and corporeal spiritual exNihilo :: "'kind \<Rightarrow> bool"
  assumes "makes god body"
    "makes god soul"
    "material body earth"
    "\<forall> m. corporeal m \<or> spiritual m"
    "\<forall> m. corporeal m \<longrightarrow> \<not> material soul m"
    "\<forall> m. spiritual m \<longrightarrow> \<not> material soul m"
    "\<forall> x. exNihilo x \<longleftrightarrow> (makes god x \<and> \<not> (\<exists> m. material x m))"
  shows "(makes god body \<and> makes god soul) \<and> (\<not> exNihilo body \<and> exNihilo soul) \<and> \<not> material soul divineSubstance"
  proof -
  note h = the_two_works_of_one_creator_in_genesis_differ_in_whether_a_material_source_can_be_assigned[where god=god and earth=earth and divineSubstance=divineSubstance and body=body and soul=soul and makes=makes and material=material and corporeal=corporeal and spiritual=spiritual and exNihilo=exNihilo, OF assms]
  show ?thesis using h by blast
qed

end
