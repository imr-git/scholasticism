theory Aquinas_ManyThinkersAndTheOneNatureThatTheyUnderstand
  imports Aquinas_TheActOfUnderstandingAndItsAttributionToThisPerson The_Pupil_Who_Has_Yet_To_Learn_Grammar
begin

lemma one_species_of_humans_would_force_one_intellect_under_a_universal_ban_on_numerically_many_immaterial_forms_of_one_kind:
  fixes first second :: "'person"
    and intellect :: "'person \<Rightarrow> 'kind"
    and species :: "'kind \<Rightarrow> 'kind"
    and immaterial :: "'kind \<Rightarrow> bool"
  assumes "immaterial (intellect first) \<and> immaterial (intellect second)"
    "species (intellect first) = species (intellect second)"
    "\<forall> x y. immaterial x \<longrightarrow> immaterial y \<longrightarrow> species x = species y \<longrightarrow> x = y"
  shows "intellect first = intellect second \<and> species (intellect first) = species (intellect second)"
  using assms by blast

lemma erasing_individual_souls_when_the_bodies_cease_would_erase_any_difference_of_retribution_grounded_in_them:
  fixes first second :: "'person"
    and afterSoul result :: "'person \<Rightarrow> 'kind"
    and bodilyDistinctionGone :: "bool"
  assumes "bodilyDistinctionGone"
    "bodilyDistinctionGone \<longrightarrow> afterSoul first = afterSoul second"
    "result first \<noteq> result second"
    "\<forall> x y. afterSoul x = afterSoul y \<longrightarrow> result x = result y"
  shows "False"
  using assms by blast

lemma individual_knowers_exclude_universal_thought_only_if_the_recipient_individuates_the_content_in_the_material_sense:
  fixes mind :: "'kind"
    and individual universal restricted :: "'kind \<Rightarrow> bool"
  assumes "individual mind"
    "\<forall> x. individual x \<longrightarrow> restricted x"
    "\<forall> x. restricted x \<longrightarrow> \<not> universal x"
  shows "restricted mind \<and> \<not> universal mind"
  using assms by blast

lemma different_intellects_would_require_another_abstraction_if_each_knows_only_its_own_singular_representation:
  fixes first second :: "'person"
    and sameObject :: "bool"
    and token :: "'person \<Rightarrow> 'kind"
    and needsAbstraction actual :: "'kind \<Rightarrow> bool"
  assumes "token first \<noteq> token second"
    "sameObject \<longrightarrow> token first = token second"
    "\<forall> x y. x \<noteq> y \<longrightarrow> needsAbstraction x"
    "\<forall> x. needsAbstraction x \<longrightarrow> \<not> actual x"
  shows "\<not> sameObject \<and> needsAbstraction (token first) \<and> \<not> actual (token first)"
  using assms by blast

lemma treating_instruction_as_transfer_of_one_numerically_identical_science_would_require_a_shared_subject:
  fixes teacher learner :: "'person"
    and science intellect :: "'person \<Rightarrow> 'kind"
    and immediateGeneration :: "bool"
  assumes "\<not> immediateGeneration"
    "immediateGeneration \<or> science teacher = science learner"
    "\<forall> x y. science x = science y \<longrightarrow> intellect x = intellect y"
  shows "science teacher = science learner \<and> intellect teacher = intellect learner"
  using assms by blast

lemma augustines_case_of_simultaneous_happiness_and_misery_excludes_identifying_the_subjects_to_whom_these_belong:
  fixes happy wretched :: "'kind"
    and blessed miserable :: "'kind \<Rightarrow> bool"
  assumes "blessed happy"
    "miserable wretched"
    "\<forall> x. blessed x \<longrightarrow> \<not> miserable x"
  shows "happy \<noteq> wretched \<and> \<not> (\<forall> x y. blessed x \<longrightarrow> miserable y \<longrightarrow> x = y)"
  using assms by metis

lemma withholding_the_formula_many_only_does_not_select_one_numerically_shared_intellect_without_an_exhaustive_alternative:
  fixes oneNumerical manyOnly oneAndMany :: "bool"
  assumes "\<not> manyOnly"
    "oneAndMany"
    "oneAndMany \<longrightarrow> \<not> oneNumerical"
  shows "\<not> (oneNumerical \<or> manyOnly) \<and> oneAndMany"
  using assms by blast

lemma the_correspondence_of_particular_causes_to_particular_effects_excludes_one_numeric_form_under_a_uniqueness_condition:
  fixes first second :: "'person"
    and form :: "'person \<Rightarrow> 'kind"
    and actualizes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "\<forall> p. actualizes (form p) p"
    "\<forall> f x y. actualizes f x \<longrightarrow> actualizes f y \<longrightarrow> x = y"
  shows "form first \<noteq> form second \<and> (\<exists> f g. actualizes f first \<and> actualizes g second \<and> f \<noteq> g)"
  using assms by metis

lemma if_a_person_is_identical_to_the_understanding_subject_then_distinct_people_cannot_share_that_same_subject:
  fixes socrates plato :: "'kind"
    and intellect :: "'kind \<Rightarrow> 'kind"
  assumes "socrates \<noteq> plato"
    "\<forall> p. p = intellect p"
  shows "intellect socrates \<noteq> intellect plato \<and> \<not> (\<exists> i. intellect socrates = i \<and> intellect plato = i)"
  using assms by metis

lemma forms_that_give_these_distinct_living_substances_their_own_existence_cannot_be_one_numeric_form_on_the_aristotelian_account:
  fixes first second :: "'person"
    and form being :: "'person \<Rightarrow> 'kind"
    and actOf :: "'kind \<Rightarrow> 'kind"
  assumes "being first \<noteq> being second"
    "\<forall> p. being p = actOf (form p)"
  shows "form first \<noteq> form second \<and> \<not> (\<exists> f. \<forall> p. form p = f)"
  using assms by metis

lemma two_hands_one_rope_and_one_hammer_separate_the_counts_of_principal_agents_instruments_and_operations:
  shows "\<exists> principal::nat \<Rightarrow> nat. \<exists> instrument::nat \<Rightarrow> nat. \<exists> operation::nat \<Rightarrow> nat. (principal 0 = principal 1 \<and> instrument 0 \<noteq> instrument 1 \<and> operation 0 \<noteq> operation 1) \<and> (principal 2 \<noteq> principal 3 \<and> instrument 2 = instrument 3 \<and> operation 2 = operation 3) \<and> (principal 4 = principal 5 \<and> instrument 4 = instrument 5 \<and> operation 4 = operation 5)"
  by (rule exI[where x="\<lambda>n::nat. if n = 2 then (1::nat) else 0"], rule exI[where x="\<lambda>n::nat. if n = 1 then (1::nat) else 0"], rule exI[where x="\<lambda>n::nat. if n = 1 then (1::nat) else 0"], simp)

lemma a_common_subject_does_not_ground_distinct_personal_acts_of_thinking_the_same_object_when_thinking_uses_no_further_organ:
  fixes socrates plato :: "'person"
    and intellect act :: "'person \<Rightarrow> 'kind"
    and operation :: "'kind \<Rightarrow> 'kind"
  assumes "act socrates \<noteq> act plato"
    "\<forall> p. act p = operation (intellect p)"
  shows "(socrates \<noteq> plato \<and> intellect socrates \<noteq> intellect plato) \<and> \<not> (\<exists> i. \<forall> p. intellect p = i)"
  proof -
  note h = personal_acts_grounded_in_their_proper_principles_exclude_a_numerically_identical_principle[where teacher=socrates and pupil=plato and intellect=intellect and act=act and operation=operation, OF assms]
  show ?thesis using h by metis
qed

lemma two_images_of_stone_in_one_thinker_can_ground_the_same_one_abstraction_of_the_nature_of_stone:
  fixes firstImage secondImage :: "'kind"
    and nature abstracted considers :: "'kind \<Rightarrow> 'kind"
  assumes "firstImage \<noteq> secondImage"
    "nature firstImage = nature secondImage"
    "\<forall> x y. nature x = nature y \<longrightarrow> abstracted x = abstracted y"
    "\<forall> x y. abstracted x = abstracted y \<longrightarrow> considers x = considers y"
  shows "(firstImage \<noteq> secondImage \<and> abstracted firstImage = abstracted secondImage) \<and> considers firstImage = considers secondImage"
  using assms by blast

lemma an_immaterial_soul_can_be_the_form_of_distinct_matter_without_being_itself_formed_out_of_matter:
  fixes first second angel :: "'person"
    and firstBody secondBody :: "'kind"
    and fromMatter :: "'person \<Rightarrow> bool"
    and informs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> fromMatter first \<and> \<not> fromMatter angel"
    "informs first firstBody \<and> informs second secondBody"
    "firstBody \<noteq> secondBody"
    "\<forall> p x y. informs p x \<longrightarrow> informs p y \<longrightarrow> x = y"
    "\<forall> x. \<not> informs angel x"
  shows "(\<not> fromMatter first \<and> first \<noteq> second \<and> first \<noteq> angel) \<and> \<not> (\<forall> p. \<not> fromMatter p \<longrightarrow> (\<forall> x. \<not> informs p x))"
  using assms by metis

lemma the_numerically_distinct_acts_of_being_of_two_souls_can_persist_after_their_respective_bodies_cease:
  fixes first second :: "'person"
    and before after :: "'person \<Rightarrow> 'kind"
    and livingBody :: "'person \<Rightarrow> bool"
  assumes "before first \<noteq> before second"
    "\<forall> p. after p = before p"
    "\<not> livingBody first \<and> \<not> livingBody second"
  shows "(\<not> livingBody first \<and> \<not> livingBody second \<and> after first \<noteq> after second) \<and> \<not> (\<exists> x. \<forall> p. after p = x)"
  using assms by metis

lemma an_individual_intellect_can_know_a_universal_through_an_individual_form_whose_content_omits_individuating_material_conditions:
  fixes mind :: "'person"
    and species :: "'kind"
    and individualMind :: "'person \<Rightarrow> bool"
    and individualForm abstracts :: "'kind \<Rightarrow> bool"
    and knowsUniversal :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "individualMind mind"
    "individualForm species \<and> abstracts species"
    "\<forall> p f. abstracts f \<longrightarrow> knowsUniversal p f"
  shows "(individualMind mind \<and> individualForm species \<and> knowsUniversal mind species) \<and> \<not> (\<forall> p f. individualMind p \<longrightarrow> individualForm f \<longrightarrow> \<not> knowsUniversal p f)"
  using assms by blast

lemma two_distinct_intelligible_likenesses_can_refer_to_one_stone_just_as_two_seers_can_perceive_one_color:
  fixes first second :: "'person"
    and stone :: "'kind"
    and likeness :: "'person \<Rightarrow> 'kind"
    and represents :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "likeness first \<noteq> likeness second"
    "represents (likeness first) stone \<and> represents (likeness second) stone"
    "\<forall> p x. represents (likeness p) x \<longrightarrow> knows p x"
  shows "(knows first stone \<and> knows second stone) \<and> \<not> (\<forall> p q x. knows p x \<longrightarrow> knows q x \<longrightarrow> likeness p = likeness q)"
  using assms by blast

lemma what_is_present_in_the_sensible_thing_can_be_intellectually_considered_without_its_mode_of_individuation:
  fixes nature :: "'kind"
    and outside thought :: "'kind"
    and presents :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and asSingular :: "'kind \<Rightarrow> bool"
  assumes "presents outside nature \<and> presents thought nature"
    "asSingular outside \<and> \<not> asSingular thought"
  shows "(presents outside nature \<and> presents thought nature \<and> outside \<noteq> thought) \<and> \<not> (\<forall> x y. presents x nature \<longrightarrow> presents y nature \<longrightarrow> (asSingular x \<longleftrightarrow> asSingular y))"
  using assms by metis

lemma the_initial_difference_between_teacher_and_pupil_requires_more_than_one_common_intrinsic_bearer_of_their_science:
  fixes teacher pupil :: "'person"
    and subject :: "'person \<Rightarrow> 'kind"
    and grammar learnedLater :: "'person \<Rightarrow> bool"
  assumes "grammar teacher"
    "\<not> grammar pupil"
    "learnedLater pupil"
    "subject teacher = subject pupil"
  shows "(grammar teacher \<and> learnedLater pupil) \<and> \<not> (\<exists>bears. \<forall> p. grammar p \<longleftrightarrow> bears (subject p))"
  proof -
  note h = knowing_grammar_and_needing_to_learn_it_cannot_be_distinguished_by_one_common_subject_alone[where subj=subject and grammar=grammar and teacher=teacher and pupil=pupil, OF assms(1,2,4)]
  show ?thesis using h assms by blast
qed

lemma unity_in_the_account_of_a_species_leaves_room_for_the_distinct_subjects_of_happiness_and_misery:
  fixes first second :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and blessed miserable :: "'person \<Rightarrow> bool"
  assumes "species first = species second"
    "blessed first \<and> miserable second"
    "\<forall> p. blessed p \<longrightarrow> \<not> miserable p"
  shows "(species first = species second \<and> first \<noteq> second) \<and> \<not> (\<forall> x y. species x = species y \<longrightarrow> x = y)"
  using assms by metis

end
