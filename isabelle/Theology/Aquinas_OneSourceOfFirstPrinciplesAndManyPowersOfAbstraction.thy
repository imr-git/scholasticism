theory Aquinas_OneSourceOfFirstPrinciplesAndManyPowersOfAbstraction
  imports Aquinas_TheSourceOfIntellectualLightAndItsParticipationInEachSoul
begin

lemma the_objection_from_separation_requires_independence_of_subsistence_to_follow_from_independence_of_an_organ:
  fixes first second :: "'person"
    and power :: "'person \<Rightarrow> 'kind"
    and organFree separate :: "'kind \<Rightarrow> bool"
  assumes "organFree (power first) \<and> organFree (power second)"
    "\<forall> x. organFree x \<longrightarrow> separate x"
    "\<forall> x y. separate x \<longrightarrow> separate y \<longrightarrow> x = y"
  shows "power first = power second \<and> separate (power first)"
  using assms by blast

lemma unity_of_the_abstracted_content_requires_an_extra_uniqueness_claim_to_identify_two_explanatory_causes:
  fixes first second :: "'person"
    and humanNature :: "'kind"
    and abstracts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "abstracts first humanNature \<and> abstracts second humanNature"
    "first \<noteq> second"
  shows "(\<exists> k. abstracts first k \<and> abstracts second k) \<and> \<not> (\<forall> x y k. abstracts x k \<longrightarrow> abstracts y k \<longrightarrow> x = y)"
  using assms by blast

lemma agreement_in_the_first_conceptions_supplies_identical_assent_without_identifying_the_principles_of_assent:
  fixes first second :: "'person"
    and principle :: "'kind \<Rightarrow> bool"
    and assents :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and power :: "'person \<Rightarrow> 'person"
  assumes "\<forall> x k. principle k \<longrightarrow> assents x k"
    "(\<forall> k. principle k \<longrightarrow> (assents first k \<longleftrightarrow> assents second k)) \<longrightarrow> power first = power second"
  shows "power first = power second \<and> (\<forall> k. principle k \<longrightarrow> assents first k \<and> assents second k)"
  using assms by blast

lemma aristotles_light_analogy_distinguishes_the_light_received_in_each_person_even_under_one_source:
  fixes first second :: "'person"
    and sun :: "'kind"
    and light :: "'person \<Rightarrow> 'kind"
    and source :: "'kind \<Rightarrow> 'kind"
    and subject :: "'kind \<Rightarrow> 'person"
  assumes "source (light first) = sun \<and> source (light second) = sun"
    "subject (light first) = first \<and> subject (light second) = second"
    "first \<noteq> second"
  shows "(light first \<noteq> light second \<and> source (light first) = sun) \<and> \<not> (\<forall> x y. source x = source y \<longrightarrow> x = y)"
  proof -
  have h: "(source (light first) = source (light second) \<and> light first \<noteq> light second) \<and> \<not> (\<forall> x y. source x = source y \<longrightarrow> x = y)" using one_sun_is_compatible_with_distinct_illuminations_in_two_recipients[where first=first and second=second and sun=sun and light=light and source=source and inEye=subject] assms by blast
  show ?thesis using h assms by blast
qed

lemma the_separate_first_principle_common_to_two_souls_and_the_intrinsic_powers_of_those_souls_have_different_conditions_of_identity:
  fixes first second :: "'person"
    and firstCause :: "'kind"
    and power external :: "'person \<Rightarrow> 'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
  assumes "external first = firstCause \<and> external second = firstCause"
    "first \<noteq> second"
    "\<forall> x. bearer (power x) = x"
  shows "(external first = external second \<and> power first \<noteq> power second) \<and> \<not> (\<forall> x y. external x = external y \<longrightarrow> power x = power y)"
  proof -
  have h: "power first \<noteq> power second" using agent_intellects_are_individuated_by_their_bearers[where firstSoul=first and secondSoul=second and agentOf=power and bearer=bearer] assms by blast
  show ?thesis using h assms by metis
qed

lemma the_agent_and_recipient_can_both_operate_without_an_organ_while_both_are_powers_of_the_soul:
  fixes agent recipient :: "'kind"
    and organFree belongs subsistsApart :: "'kind \<Rightarrow> bool"
  assumes "organFree recipient"
    "organFree recipient \<longrightarrow> organFree agent"
    "belongs agent \<and> belongs recipient"
    "\<forall> x. belongs x \<longrightarrow> \<not> subsistsApart x"
  shows "(organFree agent \<and> organFree recipient \<and> \<not> subsistsApart agent) \<and> \<not> (\<forall> x. organFree x \<longrightarrow> subsistsApart x)"
  using assms by blast

lemma one_abstracting_power_can_refer_many_individual_instances_to_one_kind_without_being_the_only_power_to_do_so:
  fixes first second :: "'person"
    and oneKind :: "'kind"
    and power :: "'person \<Rightarrow> 'person"
    and abstracted :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind"
    and instanceOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<exists> x y. x \<noteq> y \<and> instanceOf x oneKind \<and> instanceOf y oneKind"
    "\<forall> p x. instanceOf x oneKind \<longrightarrow> abstracted (power p) x = oneKind"
    "power first \<noteq> power second"
  shows "(\<exists> x y. x \<noteq> y \<and> abstracted (power first) x = abstracted (power first) y \<and> abstracted (power second) x = abstracted (power first) y) \<and> power first \<noteq> power second"
  using assms by metis

lemma distinct_intelligible_likenesses_of_a_common_form_allow_two_knowers_to_reach_one_object:
  fixes first second :: "'person"
    and stone :: "'kind"
    and likeness :: "'person \<Rightarrow> 'kind"
    and represents :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "likeness first \<noteq> likeness second"
    "represents (likeness first) stone \<and> represents (likeness second) stone"
    "\<forall> p k. represents (likeness p) k \<longrightarrow> knows p k"
  shows "(knows first stone \<and> knows second stone \<and> likeness first \<noteq> likeness second) \<and> \<not> (\<forall> p q k. knows p k \<longrightarrow> knows q k \<longrightarrow> likeness p = likeness q)"
  proof -
  have h: "(knows first stone \<and> knows second stone) \<and> \<not> (\<forall> p q k. knows p k \<longrightarrow> knows q k \<longrightarrow> likeness p = likeness q)" using two_distinct_intelligible_likenesses_can_refer_to_one_stone_just_as_two_seers_can_perceive_one_color[where first=first and second=second and stone=stone and likeness=likeness and represents=represents and knows=knows] assms by blast
  show ?thesis using h assms by blast
qed

lemma the_same_first_principle_can_be_known_by_two_intrinsic_powers_derived_from_one_first_source:
  fixes first second :: "'person"
    and principle :: "'kind"
    and power :: "'person \<Rightarrow> 'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and origin :: "'kind \<Rightarrow> 'kind"
    and recognizes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and human :: "'person \<Rightarrow> bool"
    and firstTruth :: "'kind \<Rightarrow> bool"
  assumes "human first \<and> human second"
    "firstTruth principle"
    "\<forall> p k. human p \<longrightarrow> firstTruth k \<longrightarrow> recognizes p k"
    "\<forall> p q. human p \<longrightarrow> human q \<longrightarrow> origin (power p) = origin (power q)"
    "\<forall> p. bearer (power p) = p"
    "first \<noteq> second"
  shows "(recognizes first principle \<and> recognizes second principle) \<and> (origin (power first) = origin (power second) \<and> power first \<noteq> power second)"
  proof -
  have h: "power first \<noteq> power second" using agent_intellects_are_individuated_by_their_bearers[where firstSoul=first and secondSoul=second and agentOf=power and bearer=bearer] assms by blast
  show ?thesis using h assms by blast
qed

end
