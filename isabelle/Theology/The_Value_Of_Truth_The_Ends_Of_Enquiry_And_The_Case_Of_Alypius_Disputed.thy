theory The_Value_Of_Truth_The_Ends_Of_Enquiry_And_The_Case_Of_Alypius_Disputed
  imports Curiosity_And_Knowledge Contemplation_And_Its_Limits Lombard_Wisdom_And_Connected_Virtues_Arguments Wisdoms_Addressee_And_The_Two_Directions_Of_Studiousness_Disputed
begin

lemma actualizing_the_intellect_in_one_respect_does_not_by_itself_perfect_its_whole_order_to_truth:
  fixes learned further :: "'g"
    and known required :: "'g \<Rightarrow> bool"
  assumes "known learned"
    "required further"
    "\<not> known further"
  shows "(\<exists> g. known g) \<and> \<not> (\<forall> g. required g \<longrightarrow> known g) \<and> learned \<noteq> further"
  by (rule actualization_with_respect_to_one_truth_leaves_open_another_truth[where learned=learned and further=further and known=known and required=required, OF assms])

lemma the_goodness_of_knowing_a_truth_given_by_god_does_not_make_every_purpose_of_inquiry_orderly:
  fixes acquiresTruth soughtForPride ordered :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "acquiresTruth inquiry"
    "soughtForPride inquiry"
    "\<forall> a. soughtForPride a \<longrightarrow> \<not> ordered a"
  shows "\<exists> a. acquiresTruth a \<and> \<not> ordered a"
  by (rule knowing_a_truth_and_well_ordered_pursuit_of_it_can_diverge[where acquiresTruth=acquiresTruth and soughtForPride=soughtForPride and wellOrderedInquiry=ordered and inquiry=inquiry, OF assms])

lemma daniels_students_can_receive_babylonian_learning_while_refusing_what_they_consider_defiling:
  fixes learns receives :: "'g \<Rightarrow> bool"
    and teaching food :: "'g"
  assumes "learns teaching \<and> receives teaching"
    "\<not> receives food"
  shows "(\<exists> g. learns g \<and> receives g) \<and> teaching \<noteq> food"
  using assms by metis

lemma jeromes_description_of_a_misordered_pursuit_yields_a_case_without_condemning_every_exercise_of_dialectic:
  fixes intellectual vain ordered :: "'a \<Rightarrow> bool"
    and caseStudy :: "'a"
  assumes "intellectual caseStudy"
    "vain caseStudy"
    "\<forall> a. vain a \<longrightarrow> \<not> ordered a"
  shows "\<exists> a. intellectual a \<and> \<not> ordered a"
  using assms by blast

lemma truths_which_perfect_the_intellect_in_part_need_not_supply_knowledge_of_the_highest_truth:
  fixes particular highest :: "'g"
    and known required :: "'g \<Rightarrow> bool"
  assumes "known particular"
    "required highest"
    "\<not> known highest"
  shows "(\<exists> g. known g) \<and> \<not> (\<forall> g. required g \<longrightarrow> known g) \<and> particular \<noteq> highest"
  by (rule actualization_with_respect_to_one_truth_leaves_open_another_truth[where learned=particular and further=highest and known=known and required=required, OF assms])

lemma a_use_of_true_knowledge_can_be_disordered_even_where_the_knowledge_has_a_good_object:
  fixes trueResult improperAim ordered :: "'a \<Rightarrow> bool"
    and research :: "'a"
  assumes "trueResult research"
    "improperAim research"
    "\<forall> a. improperAim a \<longrightarrow> \<not> ordered a"
  shows "\<exists> a. trueResult a \<and> \<not> ordered a"
  by (rule an_intellectually_successful_inquiry_can_still_need_a_moral_appraisal_of_why_it_was_undertaken[where trueResult=trueResult and improperAim=improperAim and ordered=ordered and inquiry=research, OF assms])

lemma a_knowable_human_truth_can_fall_outside_teaching_that_serves_faith_while_a_different_study_serves_it:
  fixes idle teaching :: "'s"
    and human knowable nourishes serves special hostile misused :: "'s \<Rightarrow> bool"
  assumes "human idle \<and> knowable idle"
    "\<not> serves idle"
    "human teaching \<and> nourishes teaching"
    "\<forall> s. nourishes s \<longrightarrow> serves s"
    "\<forall> s. special s \<longleftrightarrow> human s \<and> serves s"
    "hostile idle"
    "\<forall> s. hostile s \<longrightarrow> misused s"
  shows "(human idle \<and> knowable idle \<and> \<not> special idle) \<and> special teaching \<and> misused idle"
proof -
 have ranges: "(human idle \<and> knowable idle \<and> \<not> special idle) \<and> special teaching \<and> \<not> (\<forall>x. human x \<and> knowable x \<longrightarrow> special x)"
  by (rule knowledge_of_human_things_in_general_extends_beyond_the_knowledge_which_serves_faith[where curiosity=idle and instruction=teaching and human=human and knowable=knowable and nourishesFaith=nourishes and servesFaith=serves and specialized=special, OF assms(1-5)])
 from ranges assms(6-7) show ?thesis by blast
qed

lemma pleasure_in_sensory_use_and_interest_in_discovering_something_can_have_different_objects:
  fixes seeksExperience enjoysUse :: "'g \<Rightarrow> bool"
    and unpleasant :: "'g"
  assumes "seeksExperience unpleasant"
    "\<not> enjoysUse unpleasant"
  shows "\<not> (\<forall> g. seeksExperience g \<longrightarrow> enjoysUse g)"
  using assms by blast

lemma enjoying_a_representation_does_not_by_itself_justify_the_attention_alypius_gives_it:
  fixes enjoysRepresentation attractsToCruelty wellOrdered :: "'a \<Rightarrow> bool"
    and watching :: "'a"
  assumes "enjoysRepresentation watching"
    "attractsToCruelty watching"
    "\<forall> a. attractsToCruelty a \<longrightarrow> \<not> wellOrdered a"
  shows "\<exists> a. enjoysRepresentation a \<and> \<not> wellOrdered a"
  using assms by blast

lemma the_charge_to_care_for_ones_neighbor_does_not_justify_every_motive_for_scrutiny:
  fixes understands disparages ordered :: "'a \<Rightarrow> bool"
    and inquiry scrutiny :: "'a"
  assumes "understands inquiry"
    "disparages scrutiny"
    "\<forall> a. understands a \<longrightarrow> ordered a"
    "\<forall> a. disparages a \<longrightarrow> \<not> ordered a"
  shows "ordered inquiry \<and> \<not> ordered scrutiny"
  by (rule sensory_attention_can_serve_either_a_due_end_or_harmful_backbiting[where seeksUnderstanding=understands and seeksToDisparage=disparages and wellOrdered=ordered and inquiry=inquiry and scrutiny=scrutiny, OF assms])

lemma bedes_cases_of_spectatorship_and_fault_finding_supply_particular_objects_under_the_lust_of_the_eyes:
  fixes attendsParticular forDisparagement vice :: "'a \<Rightarrow> bool"
    and scrutiny :: "'a"
  assumes "attendsParticular scrutiny"
    "forDisparagement scrutiny"
    "\<forall> a. forDisparagement a \<longrightarrow> vice a"
  shows "\<exists> a. attendsParticular a \<and> vice a"
  using assms by blast

lemma augustines_example_of_a_disagreeable_sensory_object_separates_the_urge_to_find_out_from_a_desire_for_pleasure:
  fixes seeksExperience enjoysUse :: "'g \<Rightarrow> bool"
    and disagreeable :: "'g"
  assumes "seeksExperience disagreeable"
    "\<not> enjoysUse disagreeable"
  shows "\<not> (\<forall> g. seeksExperience g \<longrightarrow> enjoysUse g)"
  by (rule pleasure_in_sensory_use_and_interest_in_discovering_something_can_have_different_objects[where seeksExperience=seeksExperience and enjoysUse=enjoysUse and unpleasant=disagreeable, OF assms])

lemma the_harm_attributed_to_a_spectacle_depends_on_the_disposition_it_encourages:
  fixes representation promotesCruelty judgedHarmful :: "'a \<Rightarrow> bool"
    and exampleSeen other :: "'a"
  assumes "representation exampleSeen \<and> promotesCruelty exampleSeen"
    "\<forall> a. promotesCruelty a \<longrightarrow> judgedHarmful a"
    "representation other \<and> \<not> promotesCruelty other"
  shows "judgedHarmful exampleSeen \<and> \<not> (\<forall> a. representation a \<longrightarrow> promotesCruelty a)"
  using assms by blast

lemma attention_to_the_same_neighbors_deeds_can_aim_at_learning_correction_or_disparagement:
  fixes observes :: "'a \<Rightarrow> 'p"
    and edifies disparages ordered :: "'a \<Rightarrow> bool"
    and encouragement scrutiny :: "'a"
    and neighbor :: "'p"
  assumes "observes encouragement = neighbor \<and> observes scrutiny = neighbor"
    "edifies encouragement"
    "disparages scrutiny"
    "\<forall> a. edifies a \<longrightarrow> ordered a"
    "\<forall> a. disparages a \<longrightarrow> \<not> ordered a"
  shows "observes encouragement = observes scrutiny \<and> ordered encouragement \<and> \<not> ordered scrutiny"
  using assms by metis

end
