theory Aquinas_SensualityAsInclinationAndTheSensesOnWhichItDepends
  imports Aquinas_TheApprehendedObjectAndTheDifferenceBetweenTwoAppetites Lombard_Consent_And_Free_Judgment_Arguments
begin

datatype sensitive_action81 = Perceive81 | Desire81 | Execute81

fun belongs_essentially81 :: "sensitive_action81 \<Rightarrow> bool" where
  "belongs_essentially81 Perceive81 = False" |
  "belongs_essentially81 Desire81 = True" |
  "belongs_essentially81 Execute81 = False"

fun requisite_or_executive81 :: "sensitive_action81 \<Rightarrow> bool" where
  "requisite_or_executive81 Perceive81 = True" |
  "requisite_or_executive81 Desire81 = False" |
  "requisite_or_executive81 Execute81 = True"

lemma a_movement_directed_toward_what_is_sensed_can_depend_on_perception_while_differing_from_perception:
  fixes animal :: "'person"
    and perception pursuit :: "'kind"
    and senses desires discerns freelyJudges :: "'person \<Rightarrow> bool"
    and sensitive appetitive :: "'kind \<Rightarrow> bool"
  assumes "senses animal"
    "desires animal"
    "\<not> discerns animal"
    "\<forall> x. freelyJudges x \<longrightarrow> discerns x"
    "sensitive perception \<and> sensitive pursuit"
    "\<not> appetitive perception \<and> appetitive pursuit"
  shows "perception \<noteq> pursuit \<and> \<not> freelyJudges animal \<and> \<not> (\<forall> a. sensitive a \<longrightarrow> appetitive a)"
  proof -
  note h = sensing_what_is_bodily_and_desiring_what_is_bodily_are_different_acts_of_the_same_sensitive_power[where animal=animal and perceiving=perception and seeking=pursuit and senses=senses and desires=desires and discerns=discerns and freeJudgment=freelyJudges and sensitive=sensitive and appetitive=appetitive, OF assms]
  show ?thesis using h by blast
qed

lemma the_distinction_of_higher_reason_lower_reason_and_sensuality_need_not_be_a_division_of_three_cognitive_powers:
  fixes higher lower appetite :: "'person"
    and ordersAction apprehends :: "'person \<Rightarrow> bool"
  assumes "ordersAction higher \<and> ordersAction lower \<and> ordersAction appetite"
    "apprehends higher \<and> apprehends lower \<and> \<not> apprehends appetite"
  shows "(ordersAction appetite \<and> \<not> apprehends appetite) \<and> \<not> (\<forall> p. ordersAction p \<longrightarrow> apprehends p)"
  using assms by blast

lemma a_speakers_proposal_and_its_power_to_incline_a_hearer_are_distinct_features_of_the_temptation:
  fixes serpent woman :: "'person"
    and proposes persuades eats :: "'person \<Rightarrow> bool"
  assumes "proposes serpent \<and> persuades serpent \<and> \<not> eats serpent"
    "eats woman"
  shows "(proposes serpent \<and> persuades serpent \<and> serpent \<noteq> woman) \<and> \<not> (\<forall> p. persuades p \<longrightarrow> eats p)"
  using assms by metis

lemma the_senses_typical_of_an_animal_and_a_lower_rational_office_can_concern_bodily_goods_in_distinct_ways:
  fixes sensible practical :: "'person"
    and animal lowerReason broad :: "'person \<Rightarrow> bool"
  assumes "animal sensible"
    "lowerReason practical"
    "\<not> animal practical"
    "\<forall> p. broad p \<longleftrightarrow> (animal p \<or> lowerReason p)"
  shows "(broad practical \<and> \<not> animal practical) \<and> sensible \<noteq> practical \<and> \<not> (\<forall> p. broad p \<longrightarrow> animal p)"
  proof -
  note h = broad_scriptural_sensuality_can_include_an_operation_of_lower_reason_that_the_strict_sensitive_power_does_not_exercise[where sense=sensible and practical=practical and animal=animal and temporalReason=lowerReason and broad=broad, OF assms]
  show ?thesis using h by blast
qed

lemma the_knowers_possession_of_a_representation_and_the_appetites_orientation_to_an_external_thing_are_differently_completed:
  fixes animal :: "'person"
    and food :: "'kind"
    and represented desired reached :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "represented animal food"
    "desired animal food \<and> \<not> reached animal food"
  shows "(represented animal food \<and> desired animal food \<and> \<not> reached animal food) \<and> \<not> (\<forall> p x. desired p x \<longrightarrow> reached p x)"
  using assms by blast

lemma the_name_derived_from_sensual_motion_selects_the_power_for_inclination_to_a_good_apprehended_by_sense:
  fixes sensuality appetite :: "'person"
    and motion seeing :: "'kind"
    and nameAct :: "'person \<Rightarrow> 'kind"
    and kindOf :: "'kind \<Rightarrow> 'person"
  assumes "nameAct sensuality = motion"
    "kindOf motion = appetite"
    "\<forall> x. x = kindOf (nameAct x)"
    "seeing \<noteq> motion"
  shows "sensuality = appetite \<and> nameAct sensuality \<noteq> seeing"
  proof -
  note h = sensuality_is_named_from_inclination_toward_the_sensible_good[where sensuality=sensuality and sensoryMovement=motion and namedFrom=nameAct and kindOf=kindOf and senseAppetite=appetite, OF assms(1-3)]
  show ?thesis using h assms by metis
qed

lemma essential_prerequisite_and_executive_roles_in_the_sensory_response_pick_out_different_operations:
  shows "(\<forall> x. belongs_essentially81 x \<longleftrightarrow> x = Desire81) \<and> (\<forall> x. requisite_or_executive81 x \<longleftrightarrow> x \<noteq> Desire81) \<and> (requisite_or_executive81 Perceive81 \<and> requisite_or_executive81 Execute81)"
  proof -
  have essential: "belongs_essentially81 x \<longleftrightarrow> x = Desire81" for x by (cases x) simp_all
  have remaining: "requisite_or_executive81 x \<longleftrightarrow> x \<noteq> Desire81" for x by (cases x) simp_all
  show ?thesis using essential remaining by simp
qed

lemma apprehension_and_appetite_can_both_help_move_an_agent_without_sharing_the_same_mode_of_causation:
  fixes rationalAct appetite :: "'person"
    and desiredGood :: "'kind"
    and draws presents moves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "presents rationalAct desiredGood \<and> \<not> draws rationalAct desiredGood"
    "draws appetite desiredGood"
    "\<forall> p k. presents p k \<longrightarrow> moves p k"
    "\<forall> p k. draws p k \<longrightarrow> moves p k"
  shows "(moves rationalAct desiredGood \<and> moves appetite desiredGood) \<and> rationalAct \<noteq> appetite"
  using assms by metis

lemma an_invitation_can_signify_inclination_in_one_mind_without_transferring_every_property_of_the_speaker:
  fixes serpent impulse :: "'person"
    and urges speaks :: "'person \<Rightarrow> bool"
  assumes "urges serpent \<and> speaks serpent"
    "urges impulse"
    "\<not> speaks impulse"
  shows "(urges serpent \<and> urges impulse \<and> serpent \<noteq> impulse) \<and> \<not> (\<forall> p. urges p \<longrightarrow> speaks p)"
  using assms by metis

end
