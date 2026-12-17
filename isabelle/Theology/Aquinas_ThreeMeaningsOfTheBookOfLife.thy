theory Aquinas_ThreeMeaningsOfTheBookOfLife
  imports Aquinas_PrayerAsAMeansWithinProvidence
begin

lemma identifying_a_normative_book_with_the_bare_eternal_election_fails_when_one_contains_commands:
  fixes law election command :: "'kind"
    and recordsAction :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "recordsAction law command"
    "\<not> recordsAction election command"
  shows "law \<noteq> election"
  using assms by auto

lemma a_judicial_record_recalling_the_deeds_of_everyone_cannot_be_the_same_list_as_a_roll_with_selective_membership:
  fixes person :: "'kind"
    and judged recalls entered :: "'kind \<Rightarrow> bool"
  assumes "judged person"
    "\<forall> x. judged x \<longrightarrow> recalls x"
    "\<not> entered person"
  shows "recalls person \<and> \<not> (\<forall> x. recalls x \<longleftrightarrow> entered x)"
  using assms by auto

lemma a_book_of_death_follows_from_an_opposition_of_acts_only_if_the_naming_preserves_opposites:
  fixes election rejection :: "'kind"
    and rollOfLife rollOfDeath :: "'kind \<Rightarrow> bool"
    and opposite :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "opposite election rejection"
    "\<forall> x y. opposite x y \<longrightarrow> rollOfLife x \<longrightarrow> rollOfDeath y"
    "\<not> rollOfDeath rejection"
  shows "\<not> rollOfLife election"
  using assms by auto

lemma a_person_known_as_chosen_for_life_falls_within_the_glosss_explanation_of_the_living_roll:
  fixes chosenPerson mistaken :: "'kind"
    and elected knownAsChosen appearsToSelf enrolled :: "'kind \<Rightarrow> bool"
  assumes "elected chosenPerson"
    "\<forall> x. elected x \<longleftrightarrow> knownAsChosen x"
    "\<forall> x. enrolled x \<longleftrightarrow> knownAsChosen x"
    "appearsToSelf mistaken"
    "\<not> elected mistaken"
  shows "enrolled chosenPerson \<and> \<not> (\<forall> x. appearsToSelf x \<longrightarrow> enrolled x)"
  using enrollment_as_knowledge_of_those_elected[where elected=elected and knownAsChosen=knownAsChosen and inscribed=enrolled, OF assms(2,3)] assms(1,4,5) by blast

lemma the_analogy_of_a_conscript_roll_applies_to_remembered_selection_without_requiring_a_written_artifact:
  fixes person :: "'kind"
    and predestined chosen retained enrolled physicalInk :: "'kind \<Rightarrow> bool"
  assumes "predestined person"
    "\<forall> x. predestined x \<longrightarrow> chosen x"
    "\<forall> x. chosen x \<longrightarrow> retained x"
    "\<forall> x. retained x \<longrightarrow> enrolled x"
    "\<not> physicalInk person"
  shows "enrolled person \<and> \<not> (\<forall> x. enrolled x \<longrightarrow> physicalInk x)"
  using assms by auto

lemma a_single_book_name_can_apply_to_rules_deeds_and_persons_without_confusing_their_entries:
  fixes person :: "'person"
    and act :: "'kind"
    and member :: "'person \<Rightarrow> bool"
    and prescribed completed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "member person"
    "prescribed person act"
    "\<not> completed person act"
  shows "member person \<and> prescribed person act \<and> \<not> (\<forall> x a. prescribed x a \<longrightarrow> completed x a)"
  using assms by auto

lemma a_register_of_accepted_candidates_can_exclude_rejected_candidates_without_registering_them_under_an_opposed_title:
  fixes candidate :: "'kind"
    and chosen acceptedRecords rejectedRecords :: "'kind \<Rightarrow> bool"
  assumes "\<not> chosen candidate"
    "\<forall> x. acceptedRecords x \<longrightarrow> chosen x"
    "\<forall> x. rejectedRecords x \<longrightarrow> acceptedRecords x"
  shows "\<not> acceptedRecords candidate \<and> \<not> rejectedRecords candidate"
  using assms by auto

lemma one_divine_reality_can_be_considered_as_election_and_as_knowledge_of_that_election:
  fixes election knownElection :: "'person"
    and divineReality :: "'kind"
    and designates :: "'person \<Rightarrow> 'kind"
    and mentionsKnowledge :: "'person \<Rightarrow> bool"
  assumes "designates election = divineReality"
    "designates knownElection = divineReality"
    "mentionsKnowledge knownElection"
    "\<not> mentionsKnowledge election"
  shows "designates election = designates knownElection \<and> election \<noteq> knownElection"
  proof -
  have d: "election \<noteq> knownElection" using assms(3,4) by auto
  show ?thesis using d assms(1,2) by simp
qed

end
