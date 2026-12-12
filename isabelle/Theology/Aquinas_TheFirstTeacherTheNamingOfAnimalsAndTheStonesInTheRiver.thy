theory Aquinas_TheFirstTeacherTheNamingOfAnimalsAndTheStonesInTheRiver
  imports Aquinas_TheChildInPrisonAndTheThreeStepsOfIntellectualAscent
begin

lemma excluding_experience_and_innateness_leaves_infusion_open_and_does_not_settle_the_kind_of_science_it_produces:
  fixes first received :: "'item"
    and byExperience byNature byGift sameScience :: "'item \<Rightarrow> bool"
  assumes "(byExperience first \<or> byNature first \<or> byGift first)"
    "\<not> byExperience first \<and> \<not> byNature first"
    "byGift received \<and> sameScience received"
  shows "byGift first \<and> \<not> (\<forall> x. byGift x \<longrightarrow> \<not> sameScience x)"
  using assms by blast

lemma one_natural_kind_can_include_a_first_teacher_and_later_learners_whose_initial_possession_of_science_differs:
  fixes founder pupil :: "'person"
    and human teachesInitially learnsLater prepared :: "'person \<Rightarrow> bool"
  assumes "human founder \<and> human pupil"
    "teachesInitially founder \<and> learnsLater pupil"
    "\<forall> x. teachesInitially x \<longrightarrow> prepared x"
    "\<not> prepared pupil"
  shows "(human founder \<and> human pupil \<and> founder \<noteq> pupil) \<and> \<not> (\<forall> x y. human x \<longrightarrow> human y \<longrightarrow> (prepared x \<longleftrightarrow> prepared y))"
  using assms by blast

lemma growth_in_merit_and_growth_in_experiential_knowledge_do_not_require_a_larger_set_of_naturally_known_conclusions:
  fixes first later :: "'stage"
    and fact :: "'fact"
    and knows experienced :: "'stage \<Rightarrow> 'fact \<Rightarrow> bool"
    and merit :: "'stage \<Rightarrow> nat"
  assumes "\<forall> x. knows first x \<longleftrightarrow> knows later x"
    "knows first fact"
    "\<not> experienced first fact \<and> experienced later fact"
    "merit first < merit later"
  shows "(knows later fact \<and> experienced later fact) \<and> first \<noteq> later \<and> \<not> (\<exists> x. knows later x \<and> \<not> knows first x) \<and> merit first < merit later"
  using assms by blast

lemma the_names_assigned_to_the_animals_yield_an_inference_about_their_natures_under_a_premise_about_fitting_naming:
  fixes animal named fits known :: "'thing \<Rightarrow> bool"
    and unnamed :: "'thing"
  assumes "\<forall> x. animal x \<longrightarrow> named x"
    "\<forall> x. animal x \<longrightarrow> named x \<longrightarrow> fits x"
    "\<forall> x. fits x \<longrightarrow> known x"
    "\<not> animal unnamed \<and> \<not> known unnamed"
  shows "(\<forall> x. animal x \<longrightarrow> known x) \<and> \<not> (\<forall> x. known x)"
  using assms by blast

lemma the_requirement_for_a_first_teacher_follows_from_the_order_of_actual_instruction_and_has_a_determinate_range:
  fixes teachable assigned initiallyKnows :: "'fact \<Rightarrow> bool"
  assumes "\<forall> f. teachable f \<longrightarrow> assigned f"
    "\<forall> f. assigned f \<longrightarrow> initiallyKnows f"
  shows "(\<forall> f. teachable f \<longrightarrow> initiallyKnows f) \<and> (\<forall> f. \<not> initiallyKnows f \<longrightarrow> \<not> teachable f)"
  using assms by blast

lemma the_natural_conclusions_the_governors_revealed_instruction_and_the_number_of_stones_in_the_river_have_different_grounds:
  fixes natural revelation stones :: "'fact"
    and byStudy needed known :: "'fact \<Rightarrow> bool"
  assumes "byStudy natural"
    "needed revelation \<and> \<not> byStudy revelation"
    "\<forall> x. byStudy x \<longrightarrow> known x"
    "\<forall> x. needed x \<longrightarrow> known x"
    "\<forall> x. known x \<longrightarrow> needed x \<or> byStudy x"
    "\<not> needed stones \<and> \<not> byStudy stones"
  shows "(known natural \<and> known revelation \<and> \<not> known stones) \<and> (\<exists> f. known f \<and> \<not> byStudy f) \<and> \<not> (\<forall> f. known f)"
  using knowledge_needed_for_governance_does_not_extend_to_arbitrary_particulars[where practicalTeaching=revelation and stones=stones and necessaryForOffice=needed and possessed=known and naturallyDiscoverable=byStudy] assms by blast

lemma the_eyes_of_the_man_born_blind_illustrate_a_difference_in_origin_without_a_difference_in_the_kind_of_power:
  fixes healed ordinary :: "'effect"
    and extraordinary naturalCause givesSight :: "'effect \<Rightarrow> bool"
    and powerKind :: "'effect \<Rightarrow> nat"
  assumes "extraordinary healed \<and> \<not> extraordinary ordinary \<and> naturalCause ordinary"
    "givesSight healed \<and> givesSight ordinary"
    "\<forall> a b. givesSight a \<longrightarrow> givesSight b \<longrightarrow> powerKind a = powerKind b"
  shows "(powerKind healed = powerKind ordinary \<and> healed \<noteq> ordinary) \<and> \<not> (\<forall> x y. powerKind x = powerKind y \<longrightarrow> (extraordinary x \<longleftrightarrow> extraordinary y))"
  using assms by blast

lemma the_first_teachers_office_can_require_an_initial_endowment_which_subsequent_members_of_the_same_species_can_acquire_later:
  fixes adam successor :: "'person"
    and firstTeacher human equippedNow equippedLater :: "'person \<Rightarrow> bool"
  assumes "human adam \<and> human successor"
    "firstTeacher adam"
    "\<forall> x. firstTeacher x \<longrightarrow> equippedNow x"
    "\<not> equippedNow successor \<and> equippedLater successor"
  shows "(equippedNow adam \<and> equippedLater successor) \<and> \<not> firstTeacher successor \<and> \<not> (\<forall> x. human x \<longrightarrow> equippedNow x)"
  using assms by blast

lemma later_experience_can_add_a_mode_to_a_known_natural_truth_while_later_revelation_adds_a_new_supernatural_truth:
  fixes natural revealed :: "'fact"
    and initially finallyKnown byExperience newlyDisclosed :: "'fact \<Rightarrow> bool"
  assumes "initially natural \<and> finallyKnown natural \<and> byExperience natural"
    "\<not> initially revealed \<and> newlyDisclosed revealed"
    "\<forall> x. newlyDisclosed x \<longrightarrow> finallyKnown x"
  shows "(initially natural \<and> byExperience natural) \<and> (finallyKnown revealed \<and> \<not> initially revealed) \<and> natural \<noteq> revealed \<and> \<not> (\<forall> x. finallyKnown x \<longrightarrow> initially x)"
  using assms by blast

lemma teaching_another_the_truth_he_learns_does_not_make_the_teacher_the_subject_whose_personal_act_merits:
  fixes teacher student :: "'person"
    and deed :: "'act"
    and teaches :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and performs credited :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "teaches teacher student"
    "performs student deed \<and> \<not> performs teacher deed"
    "\<forall> p a. credited p a \<longleftrightarrow> performs p a"
  shows "(teaches teacher student \<and> credited student deed) \<and> \<not> credited teacher deed \<and> \<not> (\<forall> p q. teaches p q \<longrightarrow> credited q deed \<longrightarrow> credited p deed)"
  using assms by blast

end
