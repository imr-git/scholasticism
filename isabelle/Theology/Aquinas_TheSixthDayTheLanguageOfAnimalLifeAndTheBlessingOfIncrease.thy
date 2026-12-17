theory Aquinas_TheSixthDayTheLanguageOfAnimalLifeAndTheBlessingOfIncrease
  imports Aquinas_TheFifthDayTheMediumOfMotionAndTheSourceOfAnimals
begin

lemma having_a_living_soul_is_compatible_with_the_composite_animals_being_distinct_from_that_which_animates_it:
  fixes soul animal :: "'kind"
    and givesLife :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and part :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "givesLife soul animal"
    "part soul animal"
    "\<forall> x y. part x y \<longrightarrow> x \<noteq> y"
  shows "(givesLife soul animal \<and> soul \<noteq> animal) \<and> \<not> (\<forall> x y. givesLife x y \<longrightarrow> x = y)"
  using assms by blast

lemma a_domestic_quadruped_refutes_a_division_that_makes_domesticated_beasts_disjoint_from_all_quadrupeds:
  fixes ox :: "'kind"
    and domestic quadruped :: "'kind \<Rightarrow> bool"
  assumes "domestic ox"
    "\<forall> x. domestic x \<longrightarrow> quadruped x"
  shows "(domestic ox \<and> quadruped ox) \<and> \<not> (\<forall> x. quadruped x \<longrightarrow> \<not> domestic x)"
  using assms by blast

lemma mention_of_a_kind_for_every_being_in_a_kind_would_make_the_human_omission_inconsistent_with_the_narrative:
  fixes person beast :: "'kind"
    and hasKind namesKind :: "'kind \<Rightarrow> bool"
  assumes "hasKind person \<and> hasKind beast"
    "\<not> namesKind person \<and> namesKind beast"
  shows "(hasKind person \<and> \<not> namesKind person) \<and> \<not> (\<forall> x. hasKind x \<longrightarrow> namesKind x)"
  using assms by blast

lemma a_rule_of_explicit_blessing_by_similarity_to_humans_would_require_the_land_animals_blessing_to_be_repeated:
  fixes fish beast :: "'kind"
    and affinity :: "'kind \<Rightarrow> nat"
    and explicitBlessing :: "'kind \<Rightarrow> bool"
  assumes "explicitBlessing fish"
    "affinity fish < affinity beast"
    "\<forall> x y. explicitBlessing x \<longrightarrow> affinity x < affinity y \<longrightarrow> explicitBlessing y"
  shows "explicitBlessing beast \<and> (\<not> explicitBlessing beast \<longrightarrow> \<not> (\<forall> x y. explicitBlessing x \<longrightarrow> affinity x < affinity y \<longrightarrow> explicitBlessing y))"
  using assms by blast

lemma a_kind_requiring_prior_decay_could_not_appear_actually_at_institution_given_the_objectors_total_exclusion_of_decay:
  fixes kind :: "'kind"
    and arisesByDecay appears :: "'kind \<Rightarrow> bool"
    and decay :: "bool"
  assumes "arisesByDecay kind"
    "\<forall> x. arisesByDecay x \<longrightarrow> appears x \<longrightarrow> decay"
    "\<not> decay"
  shows "\<not> appears kind \<and> (\<forall> x. arisesByDecay x \<longrightarrow> \<not> appears x)"
  using assms by blast

lemma the_exclusion_of_actual_harm_in_innocence_excludes_the_creatures_presence_only_if_its_presence_always_harms:
  fixes creature :: "'kind"
    and present dangerous harms :: "'kind \<Rightarrow> bool"
  assumes "dangerous creature"
    "\<not> harms creature"
    "\<forall> x. present x \<longrightarrow> dangerous x \<longrightarrow> harms x"
  shows "\<not> present creature \<and> (present creature \<longrightarrow> \<not> (\<forall> x. present x \<longrightarrow> dangerous x \<longrightarrow> harms x))"
  using assms by blast

lemma the_command_to_earth_and_the_notice_of_land_animals_in_genesis_are_enclosed_by_the_sixth_day:
  fixes command creatures closure :: "'kind"
    and day :: "'kind \<Rightarrow> nat"
    and grouped :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "grouped command closure \<and> grouped creatures closure"
    "\<forall> x y. grouped x y \<longrightarrow> day x = day y"
    "day closure = 6"
  shows "day command = 6 \<and> day creatures = 6"
  using assms by metis

lemma the_repeated_mention_of_earth_links_the_third_days_distinction_and_the_sixth_days_terrestrial_inhabitants:
  fixes beast :: "'person"
    and earth third sixth :: "'kind"
    and rangesIn furnishes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and distinguishedOn adornedOn corresponds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and namesEarth :: "'kind \<Rightarrow> bool"
  assumes "rangesIn beast earth"
    "\<forall> x r. rangesIn x r \<longrightarrow> furnishes x r"
    "distinguishedOn earth third"
    "adornedOn earth sixth"
    "\<forall> r d e. distinguishedOn r d \<longrightarrow> adornedOn r e \<longrightarrow> corresponds e d"
    "namesEarth third \<and> namesEarth sixth"
  shows "(furnishes beast earth \<and> corresponds sixth third) \<and> (namesEarth third \<and> namesEarth sixth)"
  proof -
  note h = terrestrial_animals_complete_the_corresponding_region[where beast=beast and earth=earth and third=third and sixth=sixth and rangesIn=rangesIn and furnishes=furnishes and distinguishedOn=distinguishedOn and adornedOn=adornedOn and corresponds=corresponds, OF assms(1,2,3,4,5)]
  show ?thesis using h assms(6) by blast
qed

lemma the_causal_account_of_terrestrial_kinds_can_follow_the_fifth_day_argument_without_requiring_visible_terrestrial_animals_at_the_initial_stage:
  fixes sixth later :: "'kind"
    and power actual :: "'kind \<Rightarrow> bool"
  assumes "power sixth"
    "\<not> actual sixth"
    "actual later"
  shows "sixth \<noteq> later \<and> (power sixth \<and> actual later) \<and> \<not> (\<forall> t. power t \<longrightarrow> actual t)"
  proof -
  note h = the_reading_in_terms_of_productive_power_does_not_date_the_actual_appearance_of_each_bird_and_fish_to_that_same_stage[where fifth=sixth and later=later and power=power and actual=actual, OF assms]
  show ?thesis using h assms(1) by blast
qed

lemma fish_that_anticipate_feeding_supply_an_experimental_counterexample_to_the_universal_denial_of_memory_in_fish:
  fixes springFish :: "'kind"
    and fish learned anticipates remembers :: "'kind \<Rightarrow> bool"
  assumes "fish springFish"
    "learned springFish \<and> anticipates springFish"
    "\<forall> x. learned x \<longrightarrow> anticipates x \<longrightarrow> remembers x"
  shows "(fish springFish \<and> remembers springFish) \<and> \<not> (\<forall> x. fish x \<longrightarrow> \<not> remembers x)"
  using assms by blast

lemma a_lower_general_place_in_the_reported_order_of_animal_life_can_coexist_with_superior_skill_in_a_particular_task:
  fixes bee beast :: "'kind"
    and general skill :: "'kind \<Rightarrow> nat"
  assumes "general bee < general beast"
    "skill beast < skill bee"
  shows "(bee \<noteq> beast \<and> skill beast < skill bee) \<and> \<not> (\<forall> x y. general x < general y \<longrightarrow> skill x \<le> skill y)"
  using assms by (metis leD less_irrefl)

lemma the_quadruped_heading_covers_deer_outside_the_three_narrower_labels_and_can_also_be_a_genus_for_a_short_legged_reptile:
  fixes deer lizard :: "'kind"
    and four domestic fierce creeping :: "'kind \<Rightarrow> bool"
  assumes "four deer \<and> \<not> domestic deer \<and> \<not> fierce deer \<and> \<not> creeping deer"
    "four lizard \<and> creeping lizard"
  shows "(\<exists> x. four x \<and> \<not> (domestic x \<or> fierce x \<or> creeping x)) \<and> (\<exists> x. four x \<and> creeping x) \<and> deer \<noteq> lizard"
  using assms by blast

lemma a_rule_of_generation_shared_with_the_other_animals_can_apply_to_humans_without_their_kind_being_named_a_second_time:
  fixes human other :: "'kind"
    and reproducesLike namedKind calledImage :: "'kind \<Rightarrow> bool"
  assumes "reproducesLike human \<and> calledImage human \<and> \<not> namedKind human"
    "reproducesLike other \<and> namedKind other"
  shows "(reproducesLike human \<and> calledImage human \<and> human \<noteq> other) \<and> \<not> (\<forall> x. reproducesLike x \<longrightarrow> namedKind x)"
  using assms by blast

lemma the_gift_of_propagation_can_extend_to_a_land_animal_without_repeating_the_formula_already_spoken_over_fish_and_birds:
  fixes fish beast human :: "'kind"
    and multiplies repeatedInText :: "'kind \<Rightarrow> bool"
  assumes "multiplies fish \<and> repeatedInText fish"
    "multiplies beast \<and> \<not> repeatedInText beast"
    "multiplies human \<and> repeatedInText human"
  shows "(multiplies beast \<and> beast \<noteq> human \<and> beast \<noteq> fish) \<and> \<not> (\<forall> x. multiplies x \<longrightarrow> repeatedInText x)"
  using assms by blast

lemma the_absence_of_animal_carrion_precludes_actual_generation_by_that_route_without_excluding_the_same_power_or_other_materials:
  fixes plantRemains animalRemains :: "'kind"
    and available actuallyUsed power :: "'kind \<Rightarrow> bool"
  assumes "available plantRemains \<and> \<not> available animalRemains"
    "\<forall> x. actuallyUsed x \<longrightarrow> available x"
    "power animalRemains"
  shows "(available plantRemains \<and> \<not> actuallyUsed animalRemains \<and> power animalRemains) \<and> \<not> (\<forall> x. power x \<longrightarrow> actuallyUsed x)"
  using assms by blast

lemma the_injury_of_a_visitor_does_not_entail_that_the_tool_serves_no_purpose_in_the_craftsmans_workshop:
  fixes tool :: "'kind"
    and injures serves knownToVisitor :: "'kind \<Rightarrow> bool"
  assumes "injures tool"
    "serves tool \<and> \<not> knownToVisitor tool"
  shows "(injures tool \<and> serves tool) \<and> \<not> (\<forall> x. injures x \<longrightarrow> \<not> serves x) \<and> \<not> (\<forall> x. \<not> knownToVisitor x \<longrightarrow> \<not> serves x)"
  using assms by blast

lemma a_creatures_continuing_nature_before_and_after_the_fall_is_compatible_with_harm_arising_only_in_the_later_condition:
  fixes innocence fallen :: "'kind"
    and existsAt harms orderedUse :: "'kind \<Rightarrow> bool"
  assumes "existsAt innocence"
    "orderedUse innocence"
    "\<forall> t. orderedUse t \<longrightarrow> \<not> harms t"
    "harms fallen"
    "existsAt fallen"
  shows "(innocence \<noteq> fallen \<and> \<not> (\<forall> t. existsAt t \<longrightarrow> harms t)) \<and> (existsAt fallen \<and> harms fallen \<and> \<not> orderedUse fallen)"
  proof -
  have safe: "\<not> harms innocence" using assms(2,3) by blast
  note h = the_thorns_in_a_cultivated_field_can_become_penal_for_a_person_without_the_first_creation_of_their_kind_at_the_fall[where innocence=innocence and fall=fallen and kindPresent=existsAt and penalForFarmer=harms, OF assms(1) safe assms(4,5)]
  show ?thesis using h assms(3,4) by blast
qed

end
