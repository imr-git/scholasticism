theory Precedence_Of_The_Two_Lives
  imports The_Active_Life
begin

lemma priority_in_itself_is_compatible_with_a_different_choice_under_urgent_need:
  fixes betterInItself :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and preferableIn :: "'c \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and contemplation service :: "'a"
    and necessity :: "'c"
  assumes "betterInItself contemplation service"
    "preferableIn necessity service contemplation"
    "\<forall> c x y. preferableIn c x y \<longrightarrow> \<not> preferableIn c y x"
  shows "betterInItself contemplation service \<and> \<not> (\<forall> c. preferableIn c contemplation service)"
  using assms by blast

lemma comparison_by_kind_does_not_determine_each_individuals_merit:
  fixes kind :: "'p \<Rightarrow> 'k"
    and higherKind :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and greaterCharity greaterMerit :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and minister contemplative :: "'p"
  assumes "higherKind (kind contemplative) (kind minister)"
    "greaterCharity minister contemplative"
    "\<forall> p q. greaterCharity p q \<longrightarrow> greaterMerit p q"
  shows "higherKind (kind contemplative) (kind minister) \<and> greaterMerit minister contemplative"
  using assms by blast

lemma exercise_of_service_can_prepare_later_contemplation_while_occupying_present_attention:
  fixes occupied contemplating dispositionsImproved :: "'t \<Rightarrow> bool"
    and now later :: "'t"
  assumes "occupied now"
    "\<forall> t. occupied t \<longrightarrow> \<not> contemplating t"
    "dispositionsImproved later"
  shows "\<not> contemplating now \<and> dispositionsImproved later"
  using assms by blast

datatype form_of_life = Active_Life | Contemplative_Life

definition precedes_in_acquisition where
  "precedes_in_acquisition a b \<longleftrightarrow> a = Active_Life \<and> b = Contemplative_Life"
definition precedes_in_direction where
  "precedes_in_direction a b \<longleftrightarrow> a = Contemplative_Life \<and> b = Active_Life"

lemma priority_in_acquisition_and_priority_in_direction_can_run_opposite_ways:
  "(\<forall>a. \<not> precedes_in_acquisition a a) \<and> (\<forall>a. \<not> precedes_in_direction a a) \<and>
  precedes_in_acquisition Active_Life Contemplative_Life \<and> precedes_in_direction Contemplative_Life Active_Life"
  by (auto simp: precedes_in_acquisition_def precedes_in_direction_def)

end
