theory Aquinas_TheObjectOfScienceTheTasteOfHoneyAndTheWordFormedWithin
  imports Aquinas_TheColourOfAnAppleAndThreeDegreesOfAbstraction
begin

lemma the_presence_of_a_likeness_in_the_knower_does_not_put_the_bodily_thing_it_presents_inside_the_knower:
  fixes stone likeness :: "'thing"
    and internal known :: "'thing \<Rightarrow> bool"
    and represents :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "internal likeness \<and> \<not> internal stone"
    "represents likeness stone"
    "\<forall> r x. internal r \<longrightarrow> represents r x \<longrightarrow> known x"
  shows "(known stone \<and> \<not> internal stone) \<and> likeness \<noteq> stone \<and> \<not> (\<forall> x. known x \<longrightarrow> internal x)"
  using assms by blast

lemma the_nature_in_an_individual_and_its_mode_of_being_thought_can_have_different_bearers:
  fixes person mind :: "'bearer"
    and instantiates presentsUniversally :: "'bearer \<Rightarrow> bool"
  assumes "instantiates person \<and> \<not> presentsUniversally person"
    "presentsUniversally mind"
  shows "person \<noteq> mind \<and> \<not> (\<forall> x. instantiates x \<longrightarrow> presentsUniversally x)"
  using assms by blast

lemma signifying_an_achievement_of_thought_does_not_make_the_initial_received_species_the_thing_a_word_signifies:
  fixes name received definitionTerm :: "'item"
    and signifies :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "signifies name definitionTerm"
    "\<forall> x y. signifies name x \<longrightarrow> signifies name y \<longrightarrow> x = y"
    "definitionTerm \<noteq> received"
  shows "\<not> signifies name received \<and> (\<exists> x. signifies name x \<and> x \<noteq> received)"
  using assms by blast

lemma seeing_an_external_object_by_a_sensible_likeness_distinguishes_the_roles_used_in_the_intellectual_analogy:
  fixes apple image :: "'item"
    and isSeen byWhich :: "'item \<Rightarrow> bool"
  assumes "isSeen apple \<and> \<not> byWhich apple"
    "byWhich image"
  shows "apple \<noteq> image \<and> \<not> (\<forall> x. isSeen x \<longrightarrow> byWhich x)"
  using assms by blast

lemma natural_science_of_a_real_stone_refutes_the_thesis_that_every_primary_scientific_object_is_a_species_in_the_mind:
  fixes stone :: "'thing"
    and scientific grasped internal :: "'thing \<Rightarrow> bool"
  assumes "scientific stone"
    "\<forall> x. scientific x \<longrightarrow> grasped x"
    "\<not> internal stone"
  shows "\<not> (\<forall> x. grasped x \<longrightarrow> internal x) \<and> (\<exists> x. scientific x \<and> grasped x \<and> \<not> internal x)"
  proof -
  note h = external_subject_matter_excludes_science_of_images_alone[where stone=stone and scientificObject=scientific and understood=grasped and internalSpecies=internal, OF assms]
  show ?thesis using h assms by blast
qed

lemma two_true_reports_of_opposite_taste_appearances_do_not_make_opposite_unqualified_judgments_about_the_same_honey_both_true:
  fixes healthy impaired :: "'taster"
    and honey :: "'food"
    and seemsSweet seemsBitter :: "'taster \<Rightarrow> 'food \<Rightarrow> bool"
    and sweet bitter :: "'food \<Rightarrow> bool"
  assumes "seemsSweet healthy honey \<and> seemsBitter impaired honey"
    "\<forall> f. bitter f \<longrightarrow> \<not> sweet f"
  shows "(seemsSweet healthy honey \<and> seemsBitter impaired honey) \<and> \<not> ((\<forall> t f. seemsSweet t f \<longrightarrow> sweet f) \<and> (\<forall> t f. seemsBitter t f \<longrightarrow> bitter f))"
  using assms by blast

lemma an_action_remaining_in_the_knower_can_be_directed_to_an_external_thing_by_a_form_received_in_the_knower:
  fixes vision heating :: "'operation"
    and seer stone :: "'subject"
    and endsIn directedAt :: "'operation \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "endsIn vision seer \<and> directedAt vision stone"
    "endsIn heating stone"
    "\<forall> a x y. endsIn a x \<longrightarrow> endsIn a y \<longrightarrow> x = y"
    "seer \<noteq> stone"
  shows "\<not> endsIn vision stone \<and> vision \<noteq> heating \<and> \<not> (\<forall> a x. directedAt a x \<longrightarrow> endsIn a x)"
  using assms by blast

lemma reflecting_on_the_species_gives_it_a_secondary_place_as_object_while_it_serves_as_means_in_the_first_act:
  fixes direct reflection :: "'act"
    and stone species :: "'thing"
    and objectOf meansFor :: "'act \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "objectOf direct stone \<and> meansFor direct species"
    "objectOf reflection species"
    "\<forall> x y. objectOf direct x \<longrightarrow> objectOf direct y \<longrightarrow> x = y"
    "stone \<noteq> species"
  shows "(meansFor direct species \<and> objectOf reflection species \<and> \<not> objectOf direct species) \<and> direct \<noteq> reflection"
  using assms by blast

lemma the_identity_spoken_of_in_actual_understanding_can_be_an_identity_of_formal_content:
  fixes stone species :: "'thing"
    and presents :: "'thing \<Rightarrow> 'content"
    and inMind :: "'thing \<Rightarrow> bool"
  assumes "presents stone = presents species"
    "\<not> inMind stone \<and> inMind species"
  shows "(presents stone = presents species \<and> stone \<noteq> species) \<and> \<not> (\<forall> x y. presents x = presents y \<longrightarrow> x = y)"
  using assms by blast

lemma a_coloured_fragrant_apple_can_be_seen_as_coloured_without_the_eye_representing_its_scent:
  fixes colour scent :: "'feature"
    and inApple inSight :: "'feature \<Rightarrow> bool"
  assumes "inApple colour \<and> inApple scent"
    "inSight colour \<and> \<not> inSight scent"
  shows "(inApple scent \<and> \<not> inSight scent) \<and> colour \<noteq> scent \<and> \<not> (\<forall> f. inApple f \<longrightarrow> inSight f)"
  using assms by blast

lemma the_definition_signified_by_a_name_and_the_judgment_signified_by_an_assertion_are_products_of_the_informed_intellect:
  fixes definitionTerm formedJudgment receivedForm spokenName spokenSentence :: "'item"
    and signifies producesContent :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "signifies spokenName definitionTerm \<and> signifies spokenSentence formedJudgment"
    "producesContent receivedForm definitionTerm \<and> producesContent receivedForm formedJudgment"
    "definitionTerm \<noteq> receivedForm \<and> formedJudgment \<noteq> receivedForm"
    "\<forall> s x y. signifies s x \<longrightarrow> signifies s y \<longrightarrow> x = y"
  shows "(producesContent receivedForm definitionTerm \<and> producesContent receivedForm formedJudgment) \<and> \<not> signifies spokenName receivedForm \<and> \<not> signifies spokenSentence receivedForm"
  using assms by blast

end
