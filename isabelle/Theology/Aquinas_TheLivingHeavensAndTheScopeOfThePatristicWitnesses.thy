theory Aquinas_TheLivingHeavensAndTheScopeOfThePatristicWitnesses
  imports Aquinas_TheUsesOfDaylightSeasonsAndWeatherSigns
begin

lemma the_living_ornaments_of_a_lower_region_entail_a_living_luminary_only_if_nobility_requires_the_same_perfection_in_the_higher_region:
  fixes star fish :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and ornament living :: "'kind \<Rightarrow> bool"
  assumes "rank fish < rank star"
    "ornament fish \<and> ornament star"
    "living fish"
    "\<forall> x y. rank x < rank y \<longrightarrow> ornament x \<longrightarrow> ornament y \<longrightarrow> living x \<longrightarrow> living y"
  shows "living star \<and> fish \<noteq> star"
  using assms by (metis less_irrefl)

lemma the_premise_that_living_substance_outranks_nonliving_substance_forces_stellar_life_only_under_one_unqualified_order:
  fixes star animal :: "'kind"
    and living :: "'kind \<Rightarrow> bool"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "living animal"
    "rank animal < rank star"
    "\<forall> x y. living x \<longrightarrow> \<not> living y \<longrightarrow> rank y < rank x"
  shows "living star \<and> animal \<noteq> star"
  using assms by (metis less_asym less_irrefl)

lemma an_instrument_producing_a_living_effect_is_forced_to_be_alive_only_if_every_cause_must_have_that_life_in_its_own_right:
  fixes sun animal :: "'kind"
    and living :: "'kind \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "living animal"
    "produces sun animal"
    "\<forall> x y. produces x y \<longrightarrow> living y \<longrightarrow> living x"
  shows "living sun \<and> (\<not> living sun \<longrightarrow> \<not> (\<forall> x y. produces x y \<longrightarrow> living y \<longrightarrow> living x))"
  using assms by blast

lemma identifying_an_intrinsic_source_of_natural_motion_with_its_apprehending_mover_requires_a_uniqueness_premise:
  fixes internal mover :: "'kind"
    and principle intrinsic apprehends :: "'kind \<Rightarrow> bool"
  assumes "principle internal \<and> intrinsic internal"
    "principle mover \<and> apprehends mover"
    "\<forall> x y. principle x \<longrightarrow> principle y \<longrightarrow> x = y"
  shows "(intrinsic mover \<and> apprehends mover) \<and> internal = mover"
  using assms by metis

lemma classifying_the_first_movable_as_a_self_mover_yields_animation_given_the_objectors_restriction_of_self_motion_to_living_things:
  fixes heaven :: "'kind"
    and first selfMoves animated :: "'kind \<Rightarrow> bool"
  assumes "first heaven"
    "\<forall> x. first x \<longrightarrow> selfMoves x"
    "\<forall> x. selfMoves x \<longrightarrow> animated x"
  shows "(selfMoves heaven \<and> animated heaven) \<and> (\<forall> x. first x \<longrightarrow> animated x)"
  using assms by blast

lemma the_heavens_can_declare_the_work_of_their_maker_without_the_heavens_themselves_having_sensation:
  fixes sky :: "'kind"
    and beautiful reveals senses :: "'kind \<Rightarrow> bool"
  assumes "beautiful sky"
    "\<forall> x. beautiful x \<longrightarrow> reveals x"
    "\<not> senses sky"
  shows "(reveals sky \<and> \<not> senses sky) \<and> \<not> (\<forall> x. reveals x \<longrightarrow> senses x)"
  using assms by blast

lemma an_ordered_stellar_course_satisfies_origens_argument_for_rational_obedience_only_under_his_premise_about_the_recipient_of_a_command:
  fixes star :: "'kind"
    and ordered addressed understands obeys :: "'kind \<Rightarrow> bool"
  assumes "ordered star"
    "addressed star"
    "\<forall> x. addressed x \<longrightarrow> understands x"
    "\<forall> x. understands x \<longrightarrow> ordered x \<longrightarrow> obeys x"
  shows "(understands star \<and> obeys star) \<and> (\<not> understands star \<longrightarrow> \<not> (\<forall> x. addressed x \<longrightarrow> understands x))"
  using assms by blast

lemma the_suns_vivifying_other_things_and_its_being_a_living_animal_are_different_predicates_in_the_transmission_of_jeromes_commentary:
  fixes sun plant :: "'kind"
    and alive :: "'kind \<Rightarrow> bool"
    and vivifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "vivifies sun plant"
    "\<forall> x y. vivifies x y \<longrightarrow> alive y"
    "\<not> alive sun"
  shows "(alive plant \<and> \<not> alive sun) \<and> \<not> (\<forall> x y. vivifies x y \<longrightarrow> alive x)"
  using assms by blast

lemma augustines_question_about_stellar_rulers_splits_again_on_whether_their_presence_is_vital_union:
  fixes vital byPresence :: "'kind"
    and ruler informs :: "'kind \<Rightarrow> bool"
  assumes "ruler vital \<and> ruler byPresence"
    "informs vital \<and> \<not> informs byPresence"
  shows "(vital \<noteq> byPresence \<and> (\<exists> s. ruler s \<and> informs s)) \<and> (\<exists> s. ruler s \<and> \<not> informs s) \<and> \<not> (\<forall> s. ruler s \<longrightarrow> informs s)"
  using assms by blast

end
