theory Aquinas_TheIntellectAsAPowerAndTheWholeSoulNamedFromItsHighestPower
  imports Aquinas_ComparingPresentSensationRetainedImagesAndParticularIntentions
begin

lemma the_persistence_of_mind_without_body_and_the_dependence_of_love_on_a_lover_support_different_kinds_of_predication:
  fixes apart loveRemoved :: "'kind"
    and mind body lover love :: "'kind \<Rightarrow> bool"
  assumes "mind apart \<and> \<not> body apart"
    "\<not> lover loveRemoved"
    "\<forall> t. love t \<longrightarrow> lover t"
  shows "(mind apart \<and> \<not> body apart \<and> \<not> love loveRemoved) \<and> \<not> (\<forall> t. mind t \<longrightarrow> body t)"
  using assms by blast

lemma understanding_and_will_can_belong_to_one_mind_without_belonging_to_one_genus_by_object:
  fixes understanding will :: "'person"
    and mind :: "'kind"
    and bearer obj :: "'person \<Rightarrow> 'kind"
  assumes "bearer understanding = mind \<and> bearer will = mind"
    "obj understanding \<noteq> obj will"
  shows "(understanding \<noteq> will \<and> bearer understanding = bearer will) \<and> \<not> (\<forall> x y. bearer x = bearer y \<longrightarrow> obj x = obj y)"
  using assms by metis

lemma sharing_understanding_with_an_angel_does_not_make_every_human_operation_intellectual:
  fixes human angel animal tree stone :: "'kind"
    and existsInOrder lives senses understands :: "'kind \<Rightarrow> bool"
  assumes "existsInOrder human \<and> existsInOrder stone"
    "lives human \<and> lives tree"
    "senses human \<and> senses animal"
    "understands human \<and> understands angel"
    "\<not> senses angel"
  shows "(existsInOrder stone \<and> lives tree \<and> senses animal \<and> understands angel) \<and> (understands human \<and> senses human \<and> human \<noteq> angel)"
  using assms by metis

lemma essence_as_the_ground_of_immateriality_entails_a_ground_for_thought_without_identifying_essence_and_power:
  fixes essence capacity :: "'kind"
    and immaterial intellectual :: "'kind \<Rightarrow> bool"
    and grounds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "immaterial essence"
    "\<forall> x. immaterial x \<longrightarrow> grounds x capacity"
    "\<forall> x. grounds x capacity \<longrightarrow> intellectual capacity"
    "\<forall> x y. grounds x y \<longrightarrow> x = y"
  shows "(grounds essence capacity \<and> intellectual capacity) \<and> essence = capacity"
  using assms by blast

lemma the_aristotelian_list_includes_the_power_of_thinking_without_giving_it_to_every_living_subject:
  fixes plant human :: "'kind"
    and vital understands :: "'kind \<Rightarrow> bool"
  assumes "vital plant \<and> \<not> understands plant"
    "vital human \<and> understands human"
  shows "(plant \<noteq> human \<and> vital human \<and> understands human) \<and> \<not> (\<forall> x. vital x \<longrightarrow> understands x)"
  using assms by metis

lemma a_created_intellects_openness_to_truth_and_its_subjects_determined_existence_distinguish_the_intellect_from_essence:
  fixes human essence faculty :: "'person"
    and being thinking properAct :: "'person \<Rightarrow> 'kind"
    and openInScope :: "'kind \<Rightarrow> bool"
  assumes "openInScope (thinking human)"
    "\<not> openInScope (being human)"
    "properAct essence = being human"
    "properAct faculty = thinking human"
  shows "(thinking human \<noteq> being human \<and> essence \<noteq> faculty) \<and> \<not> (\<forall> x y. properAct x \<noteq> properAct y \<longrightarrow> x = y)"
  proof -
  have h: "(essence \<noteq> faculty \<and> properAct essence \<noteq> properAct faculty) \<and> thinking human \<noteq> being human" using the_distinct_acts_of_existing_and_understanding_require_distinct_principles_when_each_power_has_its_proper_act[where angel=human and essence=essence and faculty=faculty and properAct=properAct and openInScope=openInScope] assms by blast
  show ?thesis using h by blast
qed

lemma a_name_taken_from_the_principal_power_can_designate_the_whole_soul_without_identifying_its_two_referents:
  fixes substance faculty :: "'person"
    and wholeUse operativeUse :: "'kind"
    and names :: "'kind \<Rightarrow> 'person"
  assumes "names wholeUse = substance"
    "names operativeUse = faculty"
    "substance \<noteq> faculty"
  shows "(wholeUse \<noteq> operativeUse \<and> names wholeUse \<noteq> names operativeUse) \<and> \<not> (\<forall> x y. names x = names y)"
  using assms by metis

lemma appetite_can_follow_sense_and_intellect_in_different_modes_while_its_own_formal_object_remains_distinct:
  fixes sense passion intellect will :: "'kind"
    and organic appetitive :: "'kind \<Rightarrow> bool"
  assumes "organic sense \<and> organic passion"
    "\<not> organic intellect \<and> \<not> organic will"
    "appetitive passion \<and> appetitive will \<and> \<not> appetitive intellect"
  shows "(passion \<noteq> will \<and> intellect \<noteq> will) \<and> \<not> (\<forall> x. appetitive x \<longrightarrow> organic x) \<and> \<not> (\<forall> x. appetitive x \<longrightarrow> \<not> organic x)"
  using assms by metis

lemma angelic_cognition_can_be_wholly_intellectual_even_when_the_human_who_shares_understanding_also_perceives:
  fixes angel human :: "'person"
    and thought perception :: "'kind"
    and cognizes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intellectual :: "'kind \<Rightarrow> bool"
    and nourishes :: "'person \<Rightarrow> bool"
  assumes "\<forall> f. cognizes angel f \<longrightarrow> intellectual f"
    "cognizes human thought \<and> intellectual thought \<and> cognizes human perception \<and> \<not> intellectual perception"
    "nourishes human \<and> \<not> nourishes angel"
  shows "((\<exists> f. cognizes human f \<and> \<not> intellectual f) \<and> \<not> (\<exists> f. cognizes angel f \<and> \<not> intellectual f)) \<and> (nourishes human \<and> human \<noteq> angel)"
  proof -
  have d: "angel \<noteq> human" using an_angel_can_be_denominated_mind_from_all_its_cognition_while_a_human_has_both_intellectual_and_sensory_cognition[where angel=angel and human=human and thought=thought and perception=perception and cognizes=cognizes and intellectual=intellectual] assms by blast
  show ?thesis using d assms by metis
qed

lemma grounding_an_intellectual_power_in_an_immaterial_essence_can_preserve_the_distinction_between_ground_and_power:
  fixes intellect essence :: "'person"
    and thinking existing :: "'kind"
    and properAct :: "'person \<Rightarrow> 'kind"
    and grounds :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "properAct intellect = thinking"
    "properAct essence = existing"
    "thinking \<noteq> existing"
    "grounds essence intellect"
  shows "(grounds essence intellect \<and> essence \<noteq> intellect) \<and> \<not> (\<forall> x y. grounds x y \<longrightarrow> x = y)"
  proof -
  have h: "intellect \<noteq> essence" using the_created_intellectual_power_differs_from_essence[where intellect=intellect and essence=essence and actualizes=properAct] assms by blast
  show ?thesis using h assms by metis
qed

end
