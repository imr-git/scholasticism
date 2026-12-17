theory Aquinas_SensationIntellectAndTheLifeOfTheAnimal
  imports Aquinas_TheSubjectOfThinkingAndTheRangeOfItsObjects
begin

lemma transferring_human_subsistence_to_the_other_animals_needs_an_invariance_rule_across_the_genus:
  fixes human beast :: "'kind"
    and genus :: "'kind \<Rightarrow> nat"
    and subsistentSoul :: "'kind \<Rightarrow> bool"
  assumes "genus human = genus beast"
    "subsistentSoul human"
    "\<forall> x y. genus x = genus y \<longrightarrow> (subsistentSoul x \<longleftrightarrow> subsistentSoul y)"
  shows "subsistentSoul beast \<and> (\<not> subsistentSoul beast \<longrightarrow> \<not> (\<forall> x y. genus x = genus y \<longrightarrow> (subsistentSoul x \<longleftrightarrow> subsistentSoul y)))"
  using assms by blast

lemma the_analogy_of_reception_transfers_independent_exercise_only_if_every_receptive_power_has_the_same_relation_to_an_organ:
  fixes sense intellect :: "'kind"
    and receptive independent :: "'kind \<Rightarrow> bool"
  assumes "receptive sense \<and> receptive intellect"
    "independent intellect"
    "\<forall> x y. receptive x \<longrightarrow> receptive y \<longrightarrow> (independent x \<longleftrightarrow> independent y)"
  shows "independent sense \<and> (\<not> independent sense \<longrightarrow> \<not> (\<forall> x y. receptive x \<longrightarrow> receptive y \<longrightarrow> (independent x \<longleftrightarrow> independent y)))"
  using assms by blast

lemma the_beasts_movement_would_supply_a_separate_act_if_the_moving_soul_were_the_sole_operating_subject:
  fixes animalMove :: "'kind"
    and directedBySoul limbMoved independent :: "'kind \<Rightarrow> bool"
  assumes "directedBySoul animalMove \<and> limbMoved animalMove"
    "\<forall> m. directedBySoul m \<longrightarrow> limbMoved m \<longrightarrow> independent m"
  shows "\<exists> m. directedBySoul m \<and> independent m"
  using assms by blast

lemma the_two_chapters_of_gennadius_give_opposite_judgments_about_a_souls_life_after_the_death_of_its_body:
  fixes human beast :: "'kind"
    and animate survivesBodilyDeath :: "'kind \<Rightarrow> bool"
  assumes "animate human \<and> animate beast"
    "survivesBodilyDeath human \<and> \<not> survivesBodilyDeath beast"
  shows "(human \<noteq> beast \<and> survivesBodilyDeath human \<and> \<not> survivesBodilyDeath beast) \<and> \<not> (\<forall> x. animate x \<longrightarrow> survivesBodilyDeath x)"
  using assms by metis

lemma agreement_about_survival_can_coexist_with_different_uses_of_corporeal_for_a_created_intellectual_nature:
  fixes soul :: "'kind"
    and created localized extended broadCorporeal narrowCorporeal :: "'kind \<Rightarrow> bool"
  assumes "created soul \<and> localized soul \<and> \<not> extended soul"
    "\<forall> x. created x \<longrightarrow> localized x \<longrightarrow> broadCorporeal x"
    "\<forall> x. narrowCorporeal x \<longrightarrow> extended x"
  shows "(broadCorporeal soul \<and> \<not> narrowCorporeal soul) \<and> \<not> (\<forall> x. broadCorporeal x \<longrightarrow> narrowCorporeal x)"
  using assms by blast

lemma three_positions_on_sensing_and_thinking_differ_in_which_operations_require_a_bodily_organ:
  fixes earlier platonic aristotelian :: "'kind"
    and organicSense organicIntellect :: "'kind \<Rightarrow> bool"
  assumes "organicSense earlier \<and> organicIntellect earlier"
    "\<not> organicSense platonic \<and> \<not> organicIntellect platonic"
    "organicSense aristotelian \<and> \<not> organicIntellect aristotelian"
  shows "earlier \<noteq> platonic \<and> earlier \<noteq> aristotelian \<and> platonic \<noteq> aristotelian"
  using assms by metis

lemma if_every_operation_of_a_sensitive_soul_depends_on_an_organ_then_it_cannot_supply_the_independent_operation_required_for_subsistence:
  fixes soul :: "'person"
    and subsists :: "'person \<Rightarrow> bool"
    and performs needs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. subsists p \<longrightarrow> (\<exists> f. performs p f \<and> \<not> needs p f)"
    "\<forall> f. performs soul f \<longrightarrow> needs soul f"
  shows "\<not> subsists soul \<and> \<not> (\<exists> f. performs soul f \<and> \<not> needs soul f)"
  proof -
  note h = the_brute_soul_lacks_an_independent_operation[where soul=soul and subsists=subsists and performs=performs and requiresOrgan=needs, OF assms]
  show ?thesis using h assms(2) by blast
qed

lemma a_difference_of_substantial_form_can_distinguish_species_within_one_animal_genus:
  fixes human brute :: "'kind"
    and genus form :: "'kind \<Rightarrow> nat"
    and rational :: "nat \<Rightarrow> bool"
  assumes "genus human = genus brute"
    "rational (form human) \<and> \<not> rational (form brute)"
  shows "(genus human = genus brute \<and> form human \<noteq> form brute) \<and> \<not> (\<forall> x y. genus x = genus y \<longrightarrow> form x = form y)"
  using assms by metis

lemma the_effect_of_a_stronger_object_can_distinguish_sense_and_intellect_despite_their_common_receptivity:
  fixes sense intellect :: "'kind"
    and before after :: "'kind \<Rightarrow> nat"
    and receptive :: "'kind \<Rightarrow> bool"
  assumes "receptive sense \<and> receptive intellect"
    "after sense < before sense"
    "before intellect < after intellect"
  shows "(sense \<noteq> intellect \<and> receptive sense \<and> receptive intellect) \<and> \<not> (\<forall> x. receptive x \<longrightarrow> after x \<le> before x)"
  using assms by (metis less_asym not_less)

lemma the_bodily_conditions_of_appetite_and_of_executing_a_command_exclude_both_routes_to_an_independent_animal_motion:
  fixes motion commands executes bodily :: "'kind \<Rightarrow> bool"
  assumes "\<forall> m. motion m \<longrightarrow> commands m \<or> executes m"
    "\<forall> m. commands m \<longrightarrow> bodily m"
    "\<forall> m. executes m \<longrightarrow> bodily m"
  shows "(\<forall> m. motion m \<longrightarrow> bodily m) \<and> \<not> (\<exists> m. motion m \<and> \<not> bodily m)"
  using assms by blast

end
