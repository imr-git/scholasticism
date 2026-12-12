theory Aquinas_TheIntegrityOfTheWorldAndItsUltimatePerfection
  imports Aquinas_TheSixthDayTheLanguageOfAnimalLifeAndTheBlessingOfIncrease
begin

lemma three_distinct_later_uses_of_completion_defeat_a_uniqueness_rule_for_the_time_of_all_divine_completion:
  fixes incarnation cross endOfAge :: "'kind"
    and completed :: "'kind \<Rightarrow> bool"
    and time :: "'kind \<Rightarrow> nat"
  assumes "completed incarnation \<and> completed cross \<and> completed endOfAge"
    "time incarnation < time cross \<and> time cross < time endOfAge"
  shows "(time incarnation < time endOfAge \<and> completed cross) \<and> \<not> (\<forall> x y. completed x \<longrightarrow> completed y \<longrightarrow> time x = time y)"
  using assms by (metis less_irrefl less_trans)

lemma the_absence_of_new_making_excludes_completion_if_every_completion_requires_new_making_on_that_day:
  fixes seventh :: "'kind"
    and completes institutes :: "'kind \<Rightarrow> bool"
  assumes "\<not> institutes seventh"
    "\<forall> d. completes d \<longrightarrow> institutes d"
  shows "\<not> completes seventh \<and> (completes seventh \<longrightarrow> \<not> (\<forall> d. completes d \<longrightarrow> institutes d))"
  using assms by blast

lemma a_later_item_can_disprove_initial_completeness_only_if_the_item_itself_was_already_due_in_the_initial_whole:
  fixes later :: "'kind"
    and dueInitially alreadyPresent :: "'kind \<Rightarrow> bool"
    and initiallyComplete :: "bool"
  assumes "\<not> alreadyPresent later"
    "initiallyComplete \<longrightarrow> (\<forall> x. dueInitially x \<longrightarrow> alreadyPresent x)"
  shows "(dueInitially later \<longrightarrow> \<not> initiallyComplete) \<and> (initiallyComplete \<longrightarrow> \<not> dueInitially later)"
  using assms by blast

lemma the_hebrew_and_greek_witnesses_to_genesis_agree_on_the_day_of_rest_while_their_numbers_for_completion_differ:
  fixes greek hebrew :: "'person"
    and sixth seventh :: "'kind"
    and completes rests :: "'person \<Rightarrow> 'kind"
  assumes "sixth \<noteq> seventh"
    "completes greek = sixth"
    "completes hebrew = seventh"
    "rests greek = seventh \<and> rests hebrew = seventh"
  shows "(rests greek = rests hebrew \<and> completes greek \<noteq> completes hebrew) \<and> \<not> (\<forall> w. completes w = rests w)"
  proof -
  note h = the_two_readings_of_genesis_change_the_day_named_for_completion_while_leaving_the_day_of_rest_fixed[where greek=greek and hebrew=hebrew and sixth=sixth and seventh=seventh and completes=completes and rests=rests, OF assms]
  show ?thesis using h by blast
qed

lemma substantial_integrity_can_be_present_before_the_beatitude_of_the_saints_is_attained:
  fixes cosmos :: "'person"
    and first endOfAge :: "'kind"
    and allParts firstPerfection :: "'person \<Rightarrow> bool"
    and finalBeatitude :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and future :: "'kind \<Rightarrow> bool"
  assumes "allParts cosmos"
    "\<forall> x. allParts x \<longrightarrow> firstPerfection x"
    "finalBeatitude cosmos endOfAge"
    "\<forall> x t. finalBeatitude x t \<longrightarrow> future t"
    "\<not> future first"
  shows "(firstPerfection cosmos \<and> future endOfAge \<and> first \<noteq> endOfAge) \<and> \<not> finalBeatitude cosmos first"
  proof -
  note h = substantial_integrity_precedes_the_final_operation[where cosmos=cosmos and endOfAge=endOfAge and allParts=allParts and firstPerfection=firstPerfection and finalBeatitude=finalBeatitude and future=future, OF assms(1,2,3,4)]
  show ?thesis using h assms(4,5) by blast
qed

lemma the_harpists_end_and_the_builders_end_exemplify_an_operation_and_a_product_of_operation:
  fixes playing building house :: "'kind"
    and endOf :: "'kind \<Rightarrow> 'kind"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "endOf playing = playing"
    "endOf building = house \<and> produces building house"
    "building \<noteq> house"
  shows "(endOf playing = playing \<and> produces building (endOf building)) \<and> \<not> (\<forall> w. endOf w = w)"
  using assms by metis

lemma causal_priority_of_nature_and_grace_allows_three_distinct_consummations_of_nature_grace_and_glory:
  fixes nature grace glory :: "nat"
    and fulfilled :: "nat \<Rightarrow> bool"
  assumes "nature < grace \<and> grace < glory"
    "fulfilled glory"
    "\<forall> t. fulfilled t \<longrightarrow> glory \<le> t"
  shows "(nature < glory \<and> grace < glory) \<and> \<not> fulfilled nature \<and> \<not> fulfilled grace"
  using assms by (meson leD less_trans)

lemma the_sixth_and_seventh_day_can_mark_distinct_completions_when_integrity_precedes_the_operation_of_the_parts:
  fixes blessing governance :: "'person"
    and dedicates onSeventh institutes operates :: "'person \<Rightarrow> bool"
    and part completeBySixth :: "'kind \<Rightarrow> bool"
  assumes "dedicates blessing"
    "\<forall> w. dedicates w \<longrightarrow> onSeventh w"
    "\<forall> w. onSeventh w \<longrightarrow> \<not> institutes w"
    "\<forall> k. part k \<longrightarrow> completeBySixth k"
    "onSeventh governance \<and> operates governance"
  shows "(\<forall> k. part k \<longrightarrow> completeBySixth k) \<and> (\<exists> w. dedicates w \<and> onSeventh w \<and> \<not> institutes w) \<and> (operates governance \<and> \<not> institutes governance)"
  proof -
  note h = the_seventh_day_reading_can_include_a_blessing_of_what_was_already_complete_in_its_kinds_on_the_sixth[where blessing=blessing and dedicates=dedicates and onSeventh=onSeventh and institutes=institutes and belongToWhole=part and completeBySixth=completeBySixth, OF assms(1,2,3,4)]
  show ?thesis using h assms(3,5) by blast
qed

lemma cessation_makes_the_last_actual_step_recognizable_without_implying_that_no_further_step_was_possible:
  fixes step possibleLimit :: "nat"
    and actual :: "nat \<Rightarrow> bool"
  assumes "step < possibleLimit"
    "actual step"
    "\<forall> n. actual n \<longrightarrow> n \<le> step"
  shows "(actual step \<and> \<not> actual possibleLimit) \<and> step \<noteq> possibleLimit"
  using assms by (metis leD less_irrefl)

lemma material_causal_and_exemplary_precedence_are_sufficient_in_different_ways_without_requiring_numerical_preexistence:
  fixes eve offspring soul :: "'kind"
    and earlierSame material causal exemplar :: "'kind \<Rightarrow> bool"
  assumes "material eve"
    "causal offspring"
    "exemplar soul \<and> \<not> earlierSame soul"
  shows "(material eve \<and> causal offspring \<and> exemplar soul) \<and> \<not> (\<forall> x. (material x \<or> causal x \<or> exemplar x) \<longrightarrow> earlierSame x)"
  using assms by blast

lemma the_human_likeness_of_the_incarnation_and_the_prior_angelic_or_celestial_likeness_of_glory_leave_the_later_realization_new:
  fixes incarnation glory :: "'kind"
    and alreadyRealized likeness :: "'kind \<Rightarrow> bool"
  assumes "likeness incarnation"
    "likeness glory \<and> \<not> alreadyRealized glory"
  shows "(likeness incarnation \<and> likeness glory) \<and> \<not> (\<forall> x. likeness x \<longrightarrow> alreadyRealized x)"
  using assms by blast

end
