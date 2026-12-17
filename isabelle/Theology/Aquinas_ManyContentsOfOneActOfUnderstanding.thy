theory Aquinas_ManyContentsOfOneActOfUnderstanding
  imports Aquinas_PossessingAFormAndActuallyAttendingToIt
begin

lemma the_distinction_between_knowing_and_currently_thinking_does_not_impose_a_maximum_of_one_content_per_act:
  fixes first second third :: "'kind"
    and known considered :: "'kind \<Rightarrow> bool"
  assumes "known first \<and> known second \<and> known third"
    "considered first \<and> considered second \<and> \<not> considered third"
    "first \<noteq> second"
  shows "\<not> (\<forall> x. known x \<longrightarrow> considered x) \<and> \<not> (\<forall> x y. considered x \<longrightarrow> considered y \<longrightarrow> x = y)"
  using assms by blast

lemma one_shape_at_a_time_would_preclude_two_simultaneous_objects_if_each_object_required_a_different_informing_species:
  fixes first second :: "'person"
    and current :: "'kind"
    and speciesOf :: "'person \<Rightarrow> 'kind"
    and attended :: "'person \<Rightarrow> bool"
  assumes "speciesOf first \<noteq> speciesOf second"
    "\<forall> x. attended x \<longrightarrow> speciesOf x = current"
  shows "\<not> (attended first \<and> attended second)"
  using assms by metis

lemma the_uniqueness_of_a_movements_end_excludes_two_ends_only_as_distinct_complete_terms_of_the_same_movement:
  fixes motion :: "'person"
    and first second :: "'kind"
    and terminus :: "'person \<Rightarrow> 'kind"
    and completeEnd :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> m x. completeEnd m x \<longrightarrow> x = terminus m"
    "first \<noteq> second"
  shows "\<not> (completeEnd motion first \<and> completeEnd motion second)"
  using assms by metis

lemma the_simultaneous_apprehension_of_two_effects_does_not_reverse_the_explanatory_order_of_their_causes:
  fixes first later :: "'kind"
    and orderOf timeSeen :: "'kind \<Rightarrow> nat"
  assumes "orderOf first < orderOf later"
    "timeSeen first = timeSeen later"
  shows "first \<noteq> later \<and> \<not> (\<forall> x y. orderOf x < orderOf y \<longrightarrow> timeSeen x \<noteq> timeSeen y)"
  using assms by (metis less_irrefl)

lemma two_distinct_parts_of_one_continuum_can_be_apprehended_in_the_same_act_by_apprehending_the_whole:
  fixes first second total :: "'kind"
    and gaze :: "'person"
    and partOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and grasps :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "partOf first total \<and> partOf second total"
    "first \<noteq> second"
    "grasps gaze total"
    "\<forall> a x w. grasps a w \<longrightarrow> partOf x w \<longrightarrow> grasps a x"
  shows "(grasps gaze first \<and> grasps gaze second) \<and> \<not> (\<forall> x y. grasps gaze x \<longrightarrow> grasps gaze y \<longrightarrow> x = y)"
  using assms by blast

lemma understanding_one_proposition_or_comparison_can_require_grasping_two_distinct_constituents_together:
  fixes act :: "'person"
    and statement comparison subject predicate left right :: "'kind"
    and hasConstituent :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and understands :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "understands act statement \<and> understands act comparison"
    "hasConstituent statement subject \<and> hasConstituent statement predicate \<and> hasConstituent comparison left \<and> hasConstituent comparison right"
    "\<forall> a w x. understands a w \<longrightarrow> hasConstituent w x \<longrightarrow> understands a x"
  shows "(understands act subject \<and> understands act predicate) \<and> (understands act left \<and> understands act right)"
  using assms by blast

lemma the_one_medium_in_which_two_objects_are_known_can_unite_their_cognition_without_including_every_possible_object:
  fixes first second undisclosed :: "'person"
    and word :: "'kind"
    and inWord :: "'person \<Rightarrow> bool"
    and through :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and actOf :: "'kind \<Rightarrow> nat"
    and seenIn :: "'person \<Rightarrow> nat \<Rightarrow> bool"
  assumes "inWord first \<and> inWord second"
    "\<not> inWord undisclosed"
    "\<forall> x. inWord x \<longrightarrow> through x word"
    "\<forall> x f. through x f \<longrightarrow> seenIn x (actOf f)"
  shows "(\<exists> a. seenIn first a \<and> seenIn second a) \<and> \<not> (\<forall> x. inWord x)"
  using one_form_can_unite_several_objects_in_an_act[where word=word and inWord=inWord and through=through and actOf=actOf and seenInAct=seenIn] assms by blast

lemma augustines_possible_single_future_gaze_would_still_leave_the_formed_creature_distinct_from_divine_simplicity:
  fixes created divine :: "'kind"
    and canBeFormed singleGaze :: "'kind \<Rightarrow> bool"
  assumes "canBeFormed created"
    "\<not> canBeFormed divine"
  shows "created \<noteq> divine \<and> (singleGaze created \<longrightarrow> \<not> (\<forall> x. singleGaze x \<longrightarrow> \<not> canBeFormed x))"
  using assms by metis

lemma one_understood_whole_can_contain_two_distinct_contents_without_two_wholes_being_understood:
  fixes whole first second :: "'kind"
    and isWhole included seen :: "'kind \<Rightarrow> bool"
  assumes "isWhole whole \<and> (\<forall> x. isWhole x \<longrightarrow> x = whole)"
    "included first \<and> included second \<and> first \<noteq> second"
    "\<forall> x. included x \<longrightarrow> seen x"
  shows "(\<forall> x. isWhole x \<longrightarrow> x = whole) \<and> (\<exists> x y. seen x \<and> seen y \<and> x \<noteq> y)"
  using assms by blast

lemma one_outline_shared_by_two_different_bodies_can_serve_as_the_form_of_a_third_bodys_likeness_to_both:
  fixes exemplar first second :: "'person"
    and outline :: "'person \<Rightarrow> 'kind"
    and similar :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "outline exemplar = outline first \<and> outline exemplar = outline second"
    "\<forall> x y. outline x = outline y \<longrightarrow> similar x y"
    "first \<noteq> second"
  shows "(similar exemplar first \<and> similar exemplar second) \<and> (outline first = outline second \<and> first \<noteq> second)"
  using assms by metis

lemma the_reply_from_one_whole_applies_to_two_parts_belonging_to_one_terminal_object_of_cognition:
  fixes endObject a b :: "'kind"
    and terminal part reached :: "'kind \<Rightarrow> bool"
  assumes "terminal endObject \<and> (\<forall> x. terminal x \<longrightarrow> x = endObject)"
    "part a \<and> part b \<and> a \<noteq> b"
    "\<forall> x. part x \<longrightarrow> reached x"
  shows "(\<forall> x. terminal x \<longrightarrow> x = endObject) \<and> (\<exists> x y. reached x \<and> reached y \<and> x \<noteq> y)"
  using one_understood_whole_can_contain_two_distinct_contents_without_two_wholes_being_understood[where whole=endObject and first=a and second=b and isWhole=terminal and included=part and seen=reached] assms by blast

end
