theory The_Instant_Of_Justification_And_The_Order_Of_Its_Four_Elements
  imports Aquinas_HumanKnowledge Faith_Aversion_To_Fault_And_The_Four_Requisites_Of_Justification
begin

lemma successive_deliberation_would_make_justification_successive_if_it_were_constitutive_of_the_whole_change:
  fixes counsel conversion :: "'e"
    and successive :: "'e \<Rightarrow> bool"
    and constitutes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "successive counsel"
    "constitutes counsel conversion"
    "\<forall> x y. constitutes x y \<longrightarrow> successive x \<longrightarrow> successive y"
  shows "successive conversion"
  using assms by blast

lemma a_discursive_preparation_can_precede_an_instantaneous_consent_without_becoming_part_of_that_consent:
  fixes counsel consent :: "'e"
    and successive immediate :: "'e \<Rightarrow> bool"
    and prepares :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "prepares counsel consent \<and> successive counsel"
    "immediate consent"
    "\<forall> e. immediate e \<longrightarrow> \<not> successive e"
  shows "(prepares counsel consent \<and> \<not> successive consent) \<and> counsel \<noteq> consent"
  using assms by metis

lemma the_two_objects_would_require_successive_attention_if_each_were_apprehended_under_its_own_distinct_form:
  fixes divineGood fault :: "'e"
    and instant :: "'t"
    and attended :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and currentForm :: "'t \<Rightarrow> 'e"
    and formOf :: "'e \<Rightarrow> 'e"
    and twoActs :: "bool"
  assumes "formOf divineGood \<noteq> formOf fault"
    "\<forall> x t. attended x t \<longrightarrow> formOf x = currentForm t"
    "twoActs \<longrightarrow> attended divineGood instant \<and> attended fault instant"
  shows "\<not> twoActs"
proof -
  note different = distinct_simultaneous_intelligibles_require_a_common_form[where aThing=divineGood and bThing=fault and moment=instant and independentlyAttended=attended and speciesAt=currentForm and speciesOf=formOf, OF assms(1,2)]
  from different assms(3) show ?thesis by blast
qed

lemma the_one_affirmation_of_subject_and_predicate_supplies_a_model_for_two_ordered_respects_of_one_consent:
  fixes consent :: "'a"
    and divineGood fault :: "'o"
    and embraces rejects :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and opposedTo :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "embraces consent divineGood"
    "opposedTo fault divineGood"
    "\<forall> a x y. embraces a y \<longrightarrow> opposedTo x y \<longrightarrow> rejects a x"
  shows "\<exists> a. embraces a divineGood \<and> rejects a fault"
  using assms by blast

lemma grace_would_have_to_be_received_successively_if_every_gradable_form_were_received_successively:
  fixes grace :: "'f"
    and gradable successive :: "'f \<Rightarrow> bool"
  assumes "gradable grace"
    "\<forall> f. gradable f \<longrightarrow> successive f"
  shows "successive grace"
  using assms by blast

lemma the_variable_degree_of_light_in_air_refutes_the_general_inference_from_intensity_to_successive_reception:
  fixes light :: "'f"
    and gradable ready immediate successive :: "'f \<Rightarrow> bool"
  assumes "gradable light \<and> ready light"
    "\<forall> f. ready f \<longrightarrow> immediate f"
    "\<forall> f. immediate f \<longrightarrow> \<not> successive f"
  shows "(gradable light \<and> immediate light) \<and> \<not> (\<forall> f. gradable f \<longrightarrow> successive f)"
  using assms by blast

lemma requiring_a_form_as_a_principle_of_meritorious_action_gives_temporal_delay_only_under_a_temporal_priority_premise:
  fixes gift act :: "'e"
    and depends before :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "depends act gift"
    "\<forall> x y. depends x y \<longrightarrow> before y x"
  shows "before gift act"
  using assms by blast

lemma the_instant_at_which_a_form_is_received_can_be_the_instant_of_a_completed_operation_if_the_operation_has_no_duration:
  fixes gift willing :: "'e"
    and begins finishes :: "'e \<Rightarrow> 't"
    and atOnce :: "'e \<Rightarrow> bool"
  assumes "begins willing = begins gift"
    "atOnce willing"
    "\<forall> e. atOnce e \<longrightarrow> finishes e = begins e"
  shows "finishes willing = begins gift"
  using assms by metis

lemma postulating_a_last_instant_of_guilt_and_a_later_first_instant_of_grace_in_dense_time_requires_an_intermediate_instant:
  fixes lastGuilt firstGrace :: "'t"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "before lastGuilt firstGrace"
    "\<forall> x y. before x y \<longrightarrow> (\<exists> z. before x z \<and> before z y)"
  shows "\<exists> t. before lastGuilt t \<and> before t firstGrace"
  using assms by blast

lemma in_dense_time_a_first_instant_of_grace_can_bound_a_prior_interval_of_guilt_that_has_no_last_instant:
  fixes boundary :: "'t"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and guilty graced :: "'t \<Rightarrow> bool"
  assumes "graced boundary \<and> \<not> guilty boundary"
    "\<forall> t. before t boundary \<longrightarrow> guilty t"
    "\<forall> x y. before x y \<longrightarrow> (\<exists> z. before x z \<and> before z y)"
  shows "(graced boundary \<and> \<not> guilty boundary) \<and> (\<forall> t. before t boundary \<longrightarrow> (\<exists> u. before t u \<and> before u boundary \<and> guilty u))"
  using assms by blast

lemma the_sudden_sound_in_acts_and_its_gloss_supply_a_figure_for_the_spirits_prompt_coming:
  fixes sound descent :: "'e"
    and sudden prompt :: "'e \<Rightarrow> bool"
    and signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sudden sound \<and> signifies sound descent"
    "\<forall> s d. sudden s \<longrightarrow> signifies s d \<longrightarrow> prompt d"
  shows "sudden sound \<and> prompt descent"
  using assms by blast

lemma a_lengthy_preparation_is_compatible_with_receiving_grace_at_the_instant_of_sufficient_disposition:
  fixes disciple :: "'p"
    and precededByPreparation disposedAtBoundary delayed instantReception :: "'p \<Rightarrow> bool"
  assumes "precededByPreparation disciple"
    "disposedAtBoundary disciple"
    "\<forall> p. disposedAtBoundary p \<longrightarrow> \<not> delayed p"
    "\<forall> p. disposedAtBoundary p \<longrightarrow> \<not> delayed p \<longrightarrow> instantReception p"
  shows "(precededByPreparation disciple \<and> instantReception disciple) \<and> \<not> (\<forall> p. precededByPreparation p \<longrightarrow> delayed p)"
proof -
  note atOnce = an_instantaneously_disposed_recipient_can_receive_the_form_at_once[where a=disciple and disposedAtOnce=disposedAtBoundary and delaysReception=delayed and instantReception=instantReception, OF assms(2-4)]
  from atOnce assms(1-3) show ?thesis by blast
qed

lemma placing_every_departure_before_every_approach_would_put_remission_before_infusion:
  fixes remission infusion :: "'e"
    and departure approach :: "'e \<Rightarrow> bool"
    and prior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "departure remission \<and> approach infusion"
    "\<forall> x y. departure x \<longrightarrow> approach y \<longrightarrow> prior x y"
  shows "prior remission infusion"
  using assms by blast

lemma the_sun_and_the_receiving_air_give_opposite_explanatory_orders_for_one_illumination:
  fixes light removal :: "'e"
    and agentPrior patientPrior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "agentPrior light removal"
    "patientPrior removal light"
    "\<forall> x y. patientPrior x y \<longrightarrow> \<not> patientPrior y x"
  shows "(agentPrior light removal \<and> patientPrior removal light) \<and> \<not> (\<forall> x y. agentPrior x y \<longrightarrow> patientPrior x y)"
  using assms by blast

lemma disposition_precedes_the_reception_of_a_form_under_the_recipients_description:
  fixes consent grace :: "'e"
    and disposes beforeReception :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "disposes consent grace"
    "\<forall> d f. disposes d f \<longrightarrow> beforeReception d f"
  shows "beforeReception consent grace"
  using assms by blast

lemma the_disposing_act_of_the_giver_the_free_disposition_and_the_reception_of_the_gift_have_three_ordered_roles:
  fixes giving consent reception :: "'e"
    and before :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "before giving consent"
    "before consent reception"
    "\<forall> x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "(before giving reception \<and> before consent reception) \<and> \<not> before consent giving"
  using assms by blast

lemma treating_the_obstacle_as_externally_removed_before_the_motion_would_put_pardon_before_the_turn_to_god:
  fixes removal approach :: "'e"
    and removesObstacle reachesEnd :: "'e \<Rightarrow> bool"
    and before :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "removesObstacle removal \<and> reachesEnd approach"
    "\<forall> x y. removesObstacle x \<longrightarrow> reachesEnd y \<longrightarrow> before x y"
  shows "before removal approach"
  using assms by blast

lemma the_good_intended_explains_removal_of_an_obstacle_even_when_execution_requires_clearing_the_way_first:
  fixes goal removal :: "'e"
    and intentionPrior executionPrior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "intentionPrior goal removal"
    "executionPrior removal goal"
    "\<forall> x y. executionPrior x y \<longrightarrow> \<not> executionPrior y x"
  shows "(intentionPrior goal removal \<and> executionPrior removal goal) \<and> \<not> (\<forall> x y. intentionPrior x y \<longrightarrow> executionPrior x y)"
  using assms by blast

lemma infusion_precedes_every_other_requisite_in_nature_on_the_assumption_that_it_is_their_cause:
  fixes infusion :: "'e"
    and other :: "'e \<Rightarrow> bool"
    and causes naturallyPrior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<forall> x. other x \<longrightarrow> causes infusion x"
    "\<forall> x y. causes x y \<longrightarrow> naturallyPrior x y"
  shows "\<forall> x. other x \<longrightarrow> naturallyPrior infusion x"
  using assms by blast

lemma the_order_of_infusion_faith_aversion_and_pardon_is_strict_while_one_instant_can_belong_to_all_four:
  fixes t :: nat
  shows "\<exists>time_of :: justification_moment \<Rightarrow> nat. (\<forall>m. time_of m = t) \<and> natural_order justification_moment.Infusion < natural_order justification_moment.Remission \<and> \<not> (time_of justification_moment.Infusion < time_of justification_moment.Remission)"
proof -
  obtain time_of :: "justification_moment \<Rightarrow> nat" where common: "\<forall>m. time_of m = t" and i: "natural_order justification_moment.Infusion < natural_order justification_moment.Faith" and f: "natural_order justification_moment.Faith < natural_order justification_moment.Detestation" and r: "natural_order justification_moment.Detestation < natural_order justification_moment.Remission"
    using natural_priority_is_compatible_with_simultaneity[of t] by blast
  have ordered: "natural_order justification_moment.Infusion < natural_order justification_moment.Remission" using i f r by (meson less_trans)
  show ?thesis using common ordered by (intro exI[of _ time_of]) auto
qed

end
