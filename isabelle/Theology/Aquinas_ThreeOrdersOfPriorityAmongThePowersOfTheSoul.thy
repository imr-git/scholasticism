theory Aquinas_ThreeOrdersOfPriorityAmongThePowersOfTheSoul
  imports Aquinas_TheProperObjectOfAPowerAndTheSeveralAspectsOfOneThing
begin

lemma belonging_to_one_division_would_exclude_priority_only_if_all_its_branches_were_coequal_in_every_respect:
  fixes hearing sight :: "'kind"
    and branch :: "'kind \<Rightarrow> bool"
    and earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "branch hearing \<and> branch sight"
    "\<forall> x y. branch x \<longrightarrow> branch y \<longrightarrow> \<not> earlier x y"
  shows "\<not> earlier hearing sight \<and> \<not> earlier sight hearing"
  using assms by blast

lemma one_bearer_and_disparate_objects_would_exclude_an_order_only_if_those_were_the_only_sources_of_priority:
  fixes sight hearing :: "'person"
    and bearer obj :: "'person \<Rightarrow> 'kind"
    and precedes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and ranked :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "bearer sight = bearer hearing"
    "\<not> precedes (obj sight) (obj hearing)"
    "\<forall> p q. ranked p q \<longrightarrow> bearer p \<noteq> bearer q \<or> precedes (obj p) (obj q)"
  shows "\<not> ranked sight hearing \<and> \<not> (\<exists> r. r = hearing \<and> ranked sight r)"
  using assms by blast

lemma independent_exercises_of_sight_and_hearing_exclude_mutual_necessity_of_exercise:
  fixes silent dark :: "'kind"
    and sees hears :: "'kind \<Rightarrow> bool"
  assumes "sees silent \<and> \<not> hears silent"
    "hears dark \<and> \<not> sees dark"
  shows "(\<not> (\<forall> t. sees t \<longrightarrow> hears t) \<and> \<not> (\<forall> t. hears t \<longrightarrow> sees t)) \<and> silent \<noteq> dark"
  using assms by metis

lemma the_figure_and_faculty_series_each_have_a_one_way_inclusion_as_illustrated_by_a_triangle_and_nutritive_life:
  fixes triangle square :: "'person"
    and plant :: "'kind"
    and contains :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and senses nourishes :: "'kind \<Rightarrow> bool"
  assumes "contains square triangle \<and> \<not> contains triangle square"
    "\<forall> x. senses x \<longrightarrow> nourishes x"
    "nourishes plant \<and> \<not> senses plant"
  shows "(contains square triangle \<and> square \<noteq> triangle) \<and> (\<forall> x. senses x \<longrightarrow> nourishes x) \<and> \<not> (\<forall> x. nourishes x \<longrightarrow> senses x)"
  using assms by metis

lemma one_intellect_and_one_sensory_power_can_reverse_their_order_when_command_is_compared_with_developmental_preparation:
  fixes intellect sense :: "'kind"
    and directs prepares nature development :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "directs intellect sense"
    "prepares sense intellect"
    "\<forall> x y. directs x y \<longrightarrow> nature x y"
    "\<forall> x y. prepares x y \<longrightarrow> development x y"
    "\<forall> x y. development x y \<longrightarrow> \<not> development y x"
  shows "(nature intellect sense \<and> development sense intellect) \<and> \<not> development intellect sense \<and> \<not> (\<forall> x y. nature x y \<longrightarrow> development x y)"
  proof -
  note h = generation_and_perfection_reverse_the_order_of_faculties[where intellect=intellect and sense=sense and directs=directs and prepares=prepares and earlierInNature=nature and earlierInGeneration=development, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

lemma adding_nutritive_life_to_sensation_and_intellect_orders_all_three_in_opposite_directions:
  fixes nutrition sense intellect :: "'kind"
    and perfection onset :: "'kind \<Rightarrow> nat"
  assumes "perfection nutrition < perfection sense \<and> perfection sense < perfection intellect"
    "onset nutrition < onset sense \<and> onset sense < onset intellect"
  shows "(perfection nutrition < perfection intellect \<and> onset nutrition < onset intellect) \<and> nutrition \<noteq> intellect"
  using assms by (metis less_trans less_irrefl)

lemma placing_visible_audible_and_odorous_objects_in_an_order_does_not_make_hearing_a_condition_for_sight:
  fixes visible audible odorous :: "'person"
    and rank :: "'person \<Rightarrow> nat"
    and quiet :: "'kind"
    and sees hears :: "'kind \<Rightarrow> bool"
  assumes "rank visible < rank audible"
    "rank audible < rank odorous"
    "sees quiet \<and> \<not> hears quiet"
  shows "(rank visible < rank odorous \<and> rank audible < rank odorous) \<and> \<not> (\<forall> t. sees t \<longrightarrow> hears t)"
  proof -
  have h: "rank visible < rank odorous" using assms(1,2) by arith
  show ?thesis using h assms by blast
qed

lemma the_common_predication_of_figure_does_not_remove_a_difference_in_the_order_of_figures:
  fixes triangle quadrilateral :: "'kind"
    and figure :: "'kind \<Rightarrow> bool"
    and sides :: "'kind \<Rightarrow> nat"
  assumes "figure triangle \<and> figure quadrilateral"
    "sides triangle = 3"
    "sides quadrilateral = 4"
  shows "(figure triangle \<and> figure quadrilateral \<and> sides triangle < sides quadrilateral) \<and> \<not> (\<forall> x y. figure x \<longrightarrow> figure y \<longrightarrow> sides x = sides y)"
  proof -
  have h: "sides triangle < sides quadrilateral" using assms by simp
  show ?thesis using h assms by (metis less_irrefl)
qed

lemma the_same_soul_can_be_apt_for_two_ordered_acts_although_their_subject_is_one:
  fixes soul :: "'person"
    and first second :: "'kind"
    and can :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "can soul first \<and> can soul second"
    "before first second"
    "\<forall> x. \<not> before x x"
  shows "(can soul first \<and> can soul second \<and> first \<noteq> second) \<and> \<not> (\<forall> p x y. can p x \<longrightarrow> can p y \<longrightarrow> \<not> before x y)"
  using assms by metis

lemma independent_exercises_in_the_object_order_do_not_invalidate_preparatory_dependence_in_another_pair_of_powers:
  fixes visual :: "'kind"
    and sees hears thinks prepared :: "'kind \<Rightarrow> bool"
  assumes "sees visual \<and> \<not> hears visual"
    "\<forall> t. thinks t \<longrightarrow> prepared t"
  shows "(\<not> (\<forall> t. sees t \<longrightarrow> hears t) \<and> (\<forall> t. thinks t \<longrightarrow> prepared t)) \<and> \<not> (\<forall> t. sees t \<longrightarrow> hears t \<and> prepared t)"
  using assms by blast

end
