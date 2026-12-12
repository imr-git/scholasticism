theory Aquinas_TheSourceOfIntellectualLightAndItsParticipationInEachSoul
  imports Aquinas_WhyUnderstandingRequiresAnActualizingPowerAsWellAsARecipient
begin

lemma johns_universal_light_would_exclude_local_intellectual_agency_only_if_a_first_illuminator_excluded_a_secondary_one:
  fixes word individual :: "'person"
    and person :: "'kind"
    and illuminates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. illuminates word p"
    "individual \<noteq> word"
    "\<forall> x y p. illuminates x p \<longrightarrow> illuminates y p \<longrightarrow> x = y"
  shows "illuminates word person \<and> \<not> illuminates individual person"
  using assms by blast

lemma intermittent_human_thought_excludes_a_perpetually_active_faculty_only_if_its_presence_requires_its_bearer_always_to_think:
  fixes rest thinking :: "'kind"
    and understands :: "'kind \<Rightarrow> bool"
    and possessesAgent :: "bool"
  assumes "\<not> understands rest \<and> understands thinking"
    "possessesAgent \<longrightarrow> (\<forall> t. understands t)"
  shows "\<not> possessesAgent \<and> rest \<noteq> thinking"
  using assms by metis

lemma a_failure_to_understand_at_will_disproves_the_joint_sufficiency_of_agent_recipient_and_desire_in_the_example:
  fixes hardCase :: "'kind"
    and wills understands :: "'kind \<Rightarrow> bool"
    and agent recipient :: "bool"
  assumes "wills hardCase \<and> \<not> understands hardCase"
    "recipient"
    "agent \<longrightarrow> recipient \<longrightarrow> (\<forall> x. wills x \<longrightarrow> understands x)"
  shows "\<not> agent \<and> \<not> (\<forall> x. wills x \<longrightarrow> understands x)"
  using assms by blast

lemma a_single_subject_is_excluded_from_having_both_powers_only_if_their_actuality_and_potentiality_concern_one_identical_respect:
  fixes immateriality determinateForm :: "'kind"
    and actual potential :: "'kind \<Rightarrow> bool"
  assumes "actual immateriality"
    "potential determinateForm"
    "\<forall> r. actual r \<longrightarrow> \<not> potential r"
  shows "immateriality \<noteq> determinateForm \<and> \<not> (\<exists> r. actual r \<and> potential r)"
  using assms by metis

lemma an_intrinsic_power_would_exclude_participation_only_if_procession_from_the_souls_essence_were_an_exclusive_origin:
  fixes light :: "'kind"
    and affection habit power flows participated :: "'kind \<Rightarrow> bool"
  assumes "affection light \<or> habit light \<or> power light"
    "\<not> affection light \<and> \<not> habit light"
    "\<forall> x. power x \<longrightarrow> flows x"
    "\<forall> x. flows x \<longrightarrow> \<not> participated x"
  shows "power light \<and> flows light \<and> \<not> participated light"
  using assms by blast

lemma aristotles_location_of_both_differences_in_soul_assigns_it_both_roles_without_making_them_one_power:
  fixes makes receives :: "'person"
    and soul productive receptive :: "'kind"
    and owner role :: "'person \<Rightarrow> 'kind"
  assumes "owner makes = soul \<and> owner receives = soul"
    "productive \<noteq> receptive"
    "role makes = productive \<and> role receives = receptive"
  shows "(owner makes = owner receives \<and> makes \<noteq> receives) \<and> \<not> (\<forall> x y. owner x = owner y \<longrightarrow> x = y)"
  using assms by metis

lemma learning_what_was_not_yet_known_witnesses_the_imperfection_from_which_aquinas_reasons_to_a_higher_intellectual_source:
  fixes human :: "'person"
    and truth :: "'kind"
    and originally learned :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and perfect :: "'person \<Rightarrow> bool"
    and supports :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "learned human truth \<and> \<not> originally human truth"
    "\<forall> p. perfect p \<longrightarrow> (\<forall> f. learned p f \<longrightarrow> originally p f)"
    "\<forall> p. \<not> perfect p \<longrightarrow> (\<exists> h. perfect h \<and> supports h p)"
  shows "\<not> perfect human \<and> (\<exists> h. h \<noteq> human \<and> perfect h \<and> supports h human)"
  using assms by metis

lemma the_suns_universal_contribution_to_generation_and_the_parents_own_power_can_terminate_in_one_offspring:
  fixes sun parent offspring :: "'kind"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and generatedBy nourishedBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "causes sun offspring"
    "generatedBy offspring parent"
    "\<forall> x y. generatedBy x y \<longrightarrow> causes y x"
    "\<forall> x. \<not> generatedBy x x"
    "nourishedBy parent parent"
    "sun \<noteq> parent"
  shows "(offspring \<noteq> parent \<and> causes sun offspring \<and> causes parent offspring) \<and> \<not> (\<forall> x y z. causes x z \<longrightarrow> causes y z \<longrightarrow> x = y)"
  proof -
  have d: "offspring \<noteq> parent" using generation_reaches_another_individual[where parent=parent and offspring=offspring and generatedBy=generatedBy and nourishedBy=nourishedBy] assms by blast
  show ?thesis using d assms by blast
qed

lemma a_persons_own_act_of_abstraction_requires_an_intrinsic_principle_while_the_light_for_that_act_can_be_received:
  fixes human divine :: "'person"
    and abstraction :: "'kind"
    and personallyPerforms intrinsicPower :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and participates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "personallyPerforms human abstraction"
    "\<forall> x f. personallyPerforms x f \<longrightarrow> intrinsicPower x f"
    "participates human divine"
  shows "(intrinsicPower human abstraction \<and> participates human divine) \<and> \<not> (\<forall> x f. intrinsicPower x f \<longrightarrow> \<not> participates x divine)"
  proof -
  have h: "intrinsicPower human abstraction \<and> participates human divine" using participated_intellectual_light_is_intrinsic_to_the_soul[where human=human and divine=divine and abstraction=abstraction and personallyPerforms=personallyPerforms and intrinsicPower=intrinsicPower and participates=participates] assms by blast
  show ?thesis using h by blast
qed

lemma one_sun_is_compatible_with_distinct_illuminations_in_two_recipients:
  fixes first second :: "'person"
    and sun :: "'kind"
    and light :: "'person \<Rightarrow> 'kind"
    and source :: "'kind \<Rightarrow> 'kind"
    and inEye :: "'kind \<Rightarrow> 'person"
  assumes "source (light first) = sun \<and> source (light second) = sun"
    "inEye (light first) = first \<and> inEye (light second) = second"
    "first \<noteq> second"
  shows "(source (light first) = source (light second) \<and> light first \<noteq> light second) \<and> \<not> (\<forall> x y. source x = source y \<longrightarrow> x = y)"
  using assms by metis

lemma identifying_the_creator_as_the_source_of_participated_light_requires_the_theological_premises_about_creation_and_beatitude:
  fixes higher god soul :: "'kind"
    and creates blesses givesLight :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "creates god soul \<and> blesses god soul"
    "\<forall> x. creates x soul \<longrightarrow> blesses x soul \<longrightarrow> x = god"
    "creates higher soul \<and> blesses higher soul"
    "givesLight higher soul"
  shows "higher = god \<and> givesLight god soul \<and> creates god soul \<and> blesses god soul"
  using assms by metis

lemma universal_illumination_and_a_power_received_by_each_person_can_hold_without_identifying_any_recipient_with_the_word:
  fixes word human :: "'person"
    and power :: "'kind"
    and bestows has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and derives :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "bestows word power \<and> derives power word"
    "has human power"
    "human \<noteq> word"
  shows "((\<exists> p. has human p \<and> bestows word p \<and> derives p word) \<and> human \<noteq> word) \<and> \<not> (\<forall> x y p. has x p \<longrightarrow> bestows y p \<longrightarrow> x = y)"
  using assms by blast

lemma universal_natural_light_and_the_rule_that_all_gracious_illumination_comes_from_the_word_have_different_quantifier_scope:
  fixes person :: "'kind"
    and human naturallyLit graciouslyLit fromWord :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. human x \<longrightarrow> naturallyLit x"
    "\<forall> x. graciouslyLit x \<longrightarrow> fromWord x"
    "human person \<and> \<not> graciouslyLit person"
  shows "(naturallyLit person \<and> (\<forall> x. graciouslyLit x \<longrightarrow> fromWord x)) \<and> \<not> (\<forall> x. human x \<longrightarrow> graciouslyLit x)"
  using assms by blast

lemma intellect_in_act_and_the_constant_readiness_of_an_agent_offer_two_readings_of_aristotles_continuity:
  fixes awake resting :: "'kind"
    and agentReady recipientReady understands :: "'kind \<Rightarrow> bool"
  assumes "agentReady awake \<and> agentReady resting"
    "recipientReady awake \<and> \<not> recipientReady resting"
    "\<forall> t. understands t \<longleftrightarrow> agentReady t \<and> recipientReady t"
  shows "(understands awake \<and> \<not> understands resting) \<and> \<not> (\<forall> t. agentReady t \<longrightarrow> understands t)"
  using assms by blast

lemma an_ever_available_power_of_abstraction_does_not_supply_the_missing_images_or_principles_for_a_particular_conclusion:
  fixes learner :: "'kind"
    and underlyingPower images principles conclusion :: "'kind \<Rightarrow> bool"
  assumes "underlyingPower learner"
    "\<not> images learner \<or> \<not> principles learner"
    "\<forall> p. conclusion p \<longrightarrow> images p \<and> principles p"
  shows "(underlyingPower learner \<and> \<not> conclusion learner) \<and> \<not> (\<forall> p. underlyingPower p \<longrightarrow> conclusion p)"
  using assms by blast

lemma the_soul_and_the_phantasm_have_complementary_actualities_under_immateriality_and_under_determinate_content:
  fixes soul image :: "'person"
    and immateriality content :: "'kind"
    and actual :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actual soul immateriality \<and> \<not> actual soul content"
    "actual image content \<and> \<not> actual image immateriality"
  shows "(immateriality \<noteq> content \<and> soul \<noteq> image) \<and> \<not> (\<forall> s r t. actual s r \<longrightarrow> actual s t)"
  using assms by metis

lemma a_power_flowing_from_the_souls_created_essence_can_be_derived_from_its_creator_through_that_essence:
  fixes higher soul power :: "'kind"
    and immediate derives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "derives soul higher"
    "immediate power soul"
    "\<forall> x y. immediate x y \<longrightarrow> derives x y"
    "\<forall> x y z. derives x y \<longrightarrow> derives y z \<longrightarrow> derives x z"
    "soul \<noteq> higher"
  shows "(immediate power soul \<and> derives power higher \<and> derives power soul) \<and> \<not> (\<forall> x y z. immediate x y \<longrightarrow> derives x z \<longrightarrow> y = z)"
  using assms by metis

end
