theory Consent_The_Subject_Of_Virtue_And_Pauls_Metaphor_Of_Fidelity_Disputed
  imports The_Good_Deprived_And_The_Degrees_Of_Responsibility_For_An_Antecedent_Choice_Disputed
begin

lemma a_bodily_matter_excludes_a_disposition_of_the_soul_only_if_matter_and_subject_are_identified:
  fixes bodilyMatter inSoul :: "'v \<Rightarrow> bool"
    and chastity :: "'v"
  assumes "bodilyMatter chastity"
    "\<forall> v. bodilyMatter v \<longrightarrow> \<not> inSoul v"
  shows "\<not> inSoul chastity"
  using assms by blast

lemma being_subject_to_anothers_force_cannot_itself_constitute_voluntary_consent:
  fixes forced goesAgainstInclination knows againstWill involuntary :: "'a \<Rightarrow> bool"
    and imposedEvent :: "'a"
  assumes "\<forall> a. forced a \<longrightarrow> goesAgainstInclination a"
    "\<forall> a. knows a \<longrightarrow> goesAgainstInclination a \<longrightarrow> againstWill a"
    "\<forall> a. againstWill a \<longrightarrow> involuntary a"
    "forced imposedEvent"
    "knows imposedEvent"
  shows "involuntary imposedEvent"
  by (rule violence_and_involuntariness[where a=imposedEvent and forced=forced and opposingInclination=goesAgainstInclination and knowing=knows and againstWill=againstWill and involuntary=involuntary, OF assms])

lemma the_instance_of_chaste_conduct_in_a_person_without_faith_requires_a_distinction_between_particular_good_and_perfect_virtue:
  fixes particularGood orderedToEnd complete :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "particularGood act"
    "\<not> orderedToEnd act"
    "\<forall> a. complete a \<longrightarrow> orderedToEnd a"
  shows "particularGood act \<and> \<not> complete act"
  by (rule a_genuine_particular_good_can_fall_short_of_perfection[where civic=act and attainsTrueParticularGood=particularGood and orderedToEnd=orderedToEnd and completeVirtue=complete, OF assms])

lemma galatians_fives_classification_as_fruit_excludes_virtue_only_if_the_two_respects_cannot_be_present_in_one_case:
  fixes fruit virtuousAct :: "'a \<Rightarrow> bool"
    and chosenAct :: "'a"
  assumes "fruit chosenAct"
    "\<forall> a. fruit a \<longrightarrow> \<not> virtuousAct a"
  shows "\<not> virtuousAct chosenAct"
  using assms by blast

lemma the_call_in_augustines_admonition_applies_the_rational_measure_of_desire_to_the_husbands_conduct:
  fixes measuresDesire preservesReason virtuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "measuresDesire act"
    "\<forall> a. measuresDesire a \<longrightarrow> preservesReason a"
    "\<forall> a. preservesReason a \<longrightarrow> virtuous a"
  shows "virtuous act"
  by (rule chastity_is_classified_by_its_ordering_of_desire[where act=act and measuresDesire=measuresDesire and preservesReason=preservesReason and goodAsVirtuous=virtuous, OF assms])

lemma a_disposition_can_have_the_soul_as_subject_and_bodily_conduct_as_its_matter:
  fixes subject matter :: "'v \<Rightarrow> 'x"
    and chastity :: "'v"
    and soul body :: "'x"
  assumes "subject chastity = soul"
    "matter chastity = body"
    "soul \<noteq> body"
  shows "subject chastity \<noteq> matter chastity"
  using assms by metis

lemma an_assault_without_the_persons_consent_cannot_make_the_person_morally_responsible_for_the_assailants_act:
  fixes inflictedOn consentedTo losesChastityBy :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and assault :: "'a"
    and person :: "'p"
  assumes "inflictedOn assault person"
    "\<not> consentedTo assault person"
    "\<forall> a p. losesChastityBy a p \<longrightarrow> consentedTo a p"
  shows "inflictedOn assault person \<and> \<not> losesChastityBy assault person"
  using assms by blast

lemma augustines_requirement_of_faith_for_fully_right_ordering_does_not_erase_the_distinction_of_outward_act_and_end:
  fixes rightInPart orderedToDueEnd completeVirtue :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "rightInPart act"
    "\<not> orderedToDueEnd act"
    "\<forall> a. completeVirtue a \<longrightarrow> orderedToDueEnd a"
  shows "rightInPart act \<and> \<not> completeVirtue act"
  by (rule a_genuine_particular_good_can_fall_short_of_perfection[where civic=act and attainsTrueParticularGood=rightInPart and orderedToEnd=orderedToDueEnd and completeVirtue=completeVirtue, OF assms])

lemma the_same_rationally_ordered_act_can_also_be_a_fruit_through_delight_in_its_perfection:
  fixes producedBySpirit fitting delightful completed fruit rationallyOrdered :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "rationallyOrdered act"
    "producedBySpirit act \<and> fitting act \<and> completed act"
    "\<forall> a. fitting a \<longrightarrow> delightful a"
    "\<forall> a. producedBySpirit a \<longrightarrow> completed a \<longrightarrow> delightful a \<longrightarrow> fruit a"
  shows "rationallyOrdered act \<and> fruit act"
proof
  show "rationallyOrdered act" using assms(1) .
  show "fruit act" by (rule a_spiritual_fruit_is_an_operation_of_its_principle[where producedBySpirit=producedBySpirit and fitting=fitting and delightful=delightful and finalAct=completed, OF assms(2,3,4)])
qed

lemma augustines_ordered_movement_of_the_mind_applies_generally_if_chastity_is_meant_of_spiritual_fidelity:
  fixes virtuous ordersHigherAboveLower spirituallyChaste :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. virtuous a \<longrightarrow> ordersHigherAboveLower a"
    "\<forall> a. ordersHigherAboveLower a \<longrightarrow> spirituallyChaste a"
  shows "\<forall> a. virtuous a \<longrightarrow> spirituallyChaste a"
  using assms by blast

lemma the_etymology_of_chastity_from_chastening_excludes_a_special_matter_only_if_every_instance_of_regulation_has_that_name_properly:
  fixes rationallyRegulates strictlyChaste :: "'a \<Rightarrow> bool"
    and other :: "'a"
  assumes "rationallyRegulates other"
    "\<not> strictlyChaste other"
  shows "\<not> (\<forall> a. rationallyRegulates a \<longrightarrow> strictlyChaste a)"
  using assms by blast

lemma the_psalmists_figurative_language_of_infidelity_can_include_departures_from_god_outside_the_proper_bodily_matter:
  fixes turnsFromGod calledSpirituallyUnfaithful bodilyMatter :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "turnsFromGod choice"
    "\<forall> a. turnsFromGod a \<longrightarrow> calledSpirituallyUnfaithful a"
    "\<not> bodilyMatter choice"
  shows "\<exists> a. calledSpirituallyUnfaithful a \<and> \<not> bodilyMatter a"
  using assms by blast

lemma the_proper_chastity_classified_by_macrobius_is_a_species_of_temperance_in_the_preceding_division: "temperate_relation Chastity_Of_Act = Temperate_Species \<and> temperate_relation Chastity_Of_Act \<noteq> Temperate_Ally"
  by simp

lemma augustines_spiritual_chastity_is_illustrated_by_pauls_image_of_fidelity_to_christ:
  fixes attached spiritualChastity bodilyMatter :: "'a \<Rightarrow> bool"
    and faith :: "'a"
  assumes "attached faith"
    "\<forall> a. attached a \<longrightarrow> spiritualChastity a"
    "\<not> bodilyMatter faith"
  shows "\<exists> a. spiritualChastity a \<and> \<not> bodilyMatter a"
  by (rule the_spiritual_use_of_chastity_extends_beyond_its_proper_bodily_matter[where faith=faith and faithfulAttachment=attached and spiritualChastity=spiritualChastity and bodilyMatter=bodilyMatter, OF assms])

lemma aquinass_analogy_of_an_appetite_that_grows_through_indulgence_explains_his_specific_use_of_a_general_word_for_regulation:
  fixes indulged strengthened needsDirection :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "indulged appetite"
    "\<forall> a. indulged a \<longrightarrow> strengthened a"
    "\<forall> a. strengthened a \<longrightarrow> needsDirection a"
  shows "needsDirection appetite"
  by (rule unchecked_desire_can_grow_by_being_indulged[where desire=appetite and indulgedWithoutMeasure=indulged and strongerAppetite=strengthened and needsGuidance=needsDirection, OF assms])

lemma departure_from_spiritual_fidelity_explains_the_opposition_in_the_psalmists_metaphorical_sense:
  fixes disordersAttachment faithfulToGod bodilyMatter :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "disordersAttachment act"
    "\<forall> a. disordersAttachment a \<longrightarrow> \<not> faithfulToGod a"
    "\<not> bodilyMatter act"
  shows "\<not> faithfulToGod act \<and> \<not> bodilyMatter act"
  using assms by blast

end
