theory Aquinas_TheSoughtDoorAndTheConditionOfTheOrganOfSense
  imports Aquinas_StoredImpressionsTheDreamerAndTheInterpreter
begin

lemma a_sensory_act_can_require_an_internal_living_power_even_when_an_external_object_is_needed_to_elicit_its_exercise:
  fixes early later :: "'stage"
    and hasFaculty objectPresent senses :: "'stage \<Rightarrow> bool"
  assumes "hasFaculty early \<and> hasFaculty later"
    "\<not> objectPresent early \<and> objectPresent later"
    "\<forall> t. senses t \<longrightarrow> objectPresent t"
    "\<forall> t. hasFaculty t \<longrightarrow> objectPresent t \<longrightarrow> senses t"
  shows "(hasFaculty early \<and> \<not> senses early) \<and> senses later \<and> \<not> (\<forall> t. hasFaculty t \<longrightarrow> senses t)"
  using assms by blast

lemma a_change_in_nutritive_or_sensory_activity_does_not_entail_the_production_of_a_new_natural_power:
  fixes early later :: "'stage"
    and bearer :: "'stage \<Rightarrow> 'faculty"
    and activity :: "'stage \<Rightarrow> nat"
  assumes "bearer early = bearer later"
    "activity early < activity later"
  shows "early \<noteq> later \<and> \<not> (\<forall> t s. bearer t = bearer s \<longrightarrow> activity t = activity s)"
  using assms by (metis less_irrefl_nat)

lemma the_usual_role_of_the_sensible_object_can_remain_while_another_agent_changes_what_is_presented_to_the_organ:
  fixes helper :: "'agent"
    and surface :: "'object"
    and presents :: "'agent \<Rightarrow> 'object \<Rightarrow> bool"
    and visible seen :: "'object \<Rightarrow> bool"
  assumes "presents helper surface"
    "visible surface"
    "\<forall> a x. presents a x \<longrightarrow> visible x \<longrightarrow> seen x"
    "\<forall> x. seen x \<longrightarrow> visible x"
  shows "(presents helper surface \<and> seen surface) \<and> (\<forall> x. seen x \<longrightarrow> visible x) \<and> \<not> (\<forall> a x. presents a x \<longrightarrow> \<not> seen x)"
  using assms by blast

lemma the_search_for_lots_door_and_the_journey_to_samaria_can_persist_despite_a_particular_failure_of_recognition:
  fixes sodom syria :: "'episode"
    and door prophet :: "'object"
    and seeks locates :: "'episode \<Rightarrow> 'object \<Rightarrow> bool"
    and navigates :: "'episode \<Rightarrow> bool"
  assumes "seeks sodom door \<and> \<not> locates sodom door"
    "seeks syria prophet \<and> \<not> locates syria prophet"
    "navigates syria"
  shows "(seeks sodom door \<and> \<not> locates sodom door) \<and> (navigates syria \<and> \<not> locates syria prophet) \<and> \<not> (\<forall> e x. seeks e x \<longrightarrow> \<not> locates e x \<longrightarrow> \<not> navigates e)"
  using assms by blast

lemma a_changed_object_and_a_changed_organ_can_each_alter_sensation_while_only_one_requires_a_change_in_the_external_object:
  fixes outward inward :: "'event"
    and presents changesOrgan alters changesObject :: "'event \<Rightarrow> bool"
  assumes "presents outward"
    "changesOrgan inward"
    "\<forall> e. presents e \<longrightarrow> alters e"
    "\<forall> e. changesOrgan e \<longrightarrow> alters e"
    "changesObject outward \<and> \<not> changesObject inward"
  shows "(alters outward \<and> alters inward) \<and> outward \<noteq> inward \<and> \<not> (\<forall> e. alters e \<longrightarrow> changesObject e)"
  using sense_can_be_affected_by_an_object_or_by_the_organs_condition[where external=outward and internal=inward and presentsObject=presents and changesOrgan=changesOrgan and altersSense=alters, OF assms(1-4)] assms(5) by metis

lemma the_tongues_uniform_bitter_response_prevents_recovery_of_the_foods_actual_taste_from_that_response_alone:
  fixes sweet bitter :: "'kind"
    and bite :: "'appearance"
    and seems :: "'kind \<Rightarrow> 'appearance"
  assumes "sweet \<noteq> bitter"
    "seems sweet = bite \<and> seems bitter = bite"
  shows "(seems sweet = seems bitter) \<and> \<not> (\<exists> recover. (\<forall> x. recover (seems x) = x))"
  using a_fixed_bitter_taste_or_a_coloured_glass_can_obscure_a_difference_in_what_is_presented[where sweet=sweet and bitter=bitter and appearance=seems] assms by metis

lemma the_external_stimulus_can_be_present_to_a_living_and_a_nonliving_recipient_while_only_one_senses:
  fixes eye stone :: "'recipient"
    and exposed hasFaculty sensing :: "'recipient \<Rightarrow> bool"
  assumes "exposed eye \<and> exposed stone"
    "hasFaculty eye \<and> \<not> hasFaculty stone"
    "\<forall> x. exposed x \<longrightarrow> hasFaculty x \<longrightarrow> sensing x"
    "\<forall> x. sensing x \<longrightarrow> hasFaculty x"
  shows "(sensing eye \<and> exposed stone \<and> \<not> sensing stone) \<and> \<not> (\<forall> x. exposed x \<longrightarrow> sensing x)"
  using assms by blast

lemma the_scope_of_a_bodily_organ_condition_extends_to_nutritive_appetitive_and_sensory_operations_under_the_same_condition:
  fixes nutrition appetite sense intellect :: "'power"
    and organic canAffect :: "'power \<Rightarrow> bool"
  assumes "organic nutrition \<and> organic appetite \<and> organic sense"
    "\<forall> p. organic p \<longrightarrow> canAffect p"
    "\<not> organic intellect"
  shows "(canAffect nutrition \<and> canAffect appetite \<and> canAffect sense) \<and> \<not> (\<forall> p. organic p)"
  using assms by blast

lemma a_singular_way_of_changing_perception_can_exceed_the_usual_sensory_route_without_exceeding_the_scope_of_created_power:
  fixes occurrence :: "'event"
    and ordinary spiritual createdOrder miracle changesSense :: "'event \<Rightarrow> bool"
  assumes "\<not> ordinary occurrence"
    "spiritual occurrence"
    "\<forall> e. ordinary e \<longrightarrow> createdOrder e"
    "\<forall> e. spiritual e \<longrightarrow> createdOrder e"
    "\<forall> e. miracle e \<longrightarrow> \<not> createdOrder e"
    "changesSense occurrence"
  shows "(changesSense occurrence \<and> \<not> ordinary occurrence \<and> \<not> miracle occurrence) \<and> \<not> (\<forall> e. \<not> ordinary e \<longrightarrow> miracle e)"
  using exceeding_the_scope_of_bodies_can_be_true_of_an_effect_which_fails_the_stricter_test_of_exceeding_all_creation[where caseGiven=occurrence and bodily=ordinary and angelic=spiritual and createdOrder=createdOrder and strict=miracle, OF assms(1-5)] assms by blast

end
