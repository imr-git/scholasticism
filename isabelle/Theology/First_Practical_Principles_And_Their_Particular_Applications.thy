theory First_Practical_Principles_And_Their_Particular_Applications
  imports The_Use_Of_Knowledge_And_The_Grounds_Of_Responsibility_Under_Passion Aquinas_TwoWaysOfBeingPresentToABodilyPlace Aquinas_ConscienceAsTestimonyDirectionAndJudgmentAfterAnAct Common_Moral_Principles_Exceptional_Cases_And_Renewal_Of_Judgment
begin

lemma the_law_of_the_mind_that_assents_in_the_damascene_can_be_named_without_supposing_the_approved_precept_is_always_followed:
  fixes rule :: "'e"
    and approves follows opposedAction callsLawOfMind :: "'e \<Rightarrow> bool"
  assumes "approves rule"
    "opposedAction rule"
    "\<forall> x. opposedAction x \<longrightarrow> \<not> follows x"
    "\<forall> x. approves x \<longrightarrow> callsLawOfMind x"
  shows "(callsLawOfMind rule \<and> approves rule \<and> \<not> follows rule) \<and> \<not> (\<forall> x. callsLawOfMind x \<longrightarrow> follows x)"
proof -
 note h = the_law_of_the_mind_can_agree_with_a_precept_even_when_the_person_acts_against_it[where rule=rule and approves=approves and follows=follows and opposedAction=opposedAction, OF assms(1-3)]
 from h assms(4) show ?thesis by blast
qed

lemma the_moderate_drink_allowed_to_timothy_can_leave_the_capacity_for_abstinence_intact_and_jobs_trial_can_manifest_a_virtue_already_present:
  fixes earlier trial allowance :: "'t"
    and patient manifeste abstains ableToAbstain :: "'t \<Rightarrow> bool"
  assumes "patient earlier \<and> \<not> manifeste earlier"
    "patient trial \<and> manifeste trial"
    "\<not> abstains allowance"
    "ableToAbstain allowance"
  shows "(patient earlier \<and> patient trial \<and> earlier \<noteq> trial) \<and> (ableToAbstain allowance \<and> \<not> abstains allowance) \<and> \<not> (\<forall> t. patient t \<longrightarrow> manifeste t)"
  using assms by blast

lemma the_product_of_speaking_grammatically_can_be_correct_even_though_it_is_not_the_speakers_habit_that_produces_it:
  fixes grammar first second :: "'e"
    and producedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and correct :: "'e \<Rightarrow> bool"
  assumes "producedBy first grammar \<and> producedBy second grammar"
    "first \<noteq> second"
    "\<forall> x. producedBy x grammar \<longrightarrow> correct x"
  shows "(correct first \<and> correct second) \<and> \<not> (\<forall> x. producedBy x grammar \<longrightarrow> x = grammar)"
  using assms by blast

lemma boethiuss_learned_example_restricts_angelic_presence_by_dimensions_while_allowing_the_application_of_power_at_a_place:
  fixes angel body :: "'p"
    and place :: "'l"
    and acts present measured :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
    and extended :: "'p \<Rightarrow> bool"
    and learned novice :: "'p"
    and understands :: "'p \<Rightarrow> bool"
  assumes "acts angel place"
    "\<forall> x p. acts x p \<longrightarrow> present x p"
    "\<forall> x p. measured x p \<longrightarrow> extended x"
    "\<not> extended angel"
    "present body place \<and> measured body place"
    "understands learned \<and> \<not> understands novice"
  shows "(present angel place \<and> \<not> measured angel place) \<and> (learned \<noteq> novice \<and> \<not> (\<forall> x. present x place \<longrightarrow> measured x place))"
proof -
 note h = the_contact_of_an_extended_body_and_the_reach_of_an_angelic_power_do_not_supply_the_same_measure[where angel=angel and body=body and place=place and acts=acts and present=present and measured=measured and extended=extended, OF assms(1-5)]
 from h assms(6) show ?thesis by blast
qed

lemma the_three_orders_of_inclination_include_life_and_the_education_of_children_while_the_inquiry_about_god_and_the_order_of_life_together_are_properly_rational:
  fixes life upbringing truth society :: "'g"
    and substantial animal rational recognized pursue :: "'g \<Rightarrow> bool"
  assumes "substantial life"
    "animal upbringing"
    "rational truth \<and> rational society"
    "\<forall> g. substantial g \<or> animal g \<or> rational g \<longrightarrow> recognized g"
    "\<forall> g. recognized g \<longrightarrow> pursue g"
    "\<not> animal truth"
  shows "(pursue life \<and> pursue upbringing \<and> pursue truth \<and> pursue society) \<and> \<not> (\<forall> g. pursue g \<longrightarrow> animal g)"
  using assms by blast

lemma a_common_sense_of_equality_can_cover_transitivity_and_subtraction_without_every_learner_grasping_the_technical_meaning_of_incorporeality:
  fixes novice :: "'p"
    and understandsEquality understandsIncorporeal :: "'p \<Rightarrow> bool"
    and x y z k :: "nat"
  assumes "x = z"
    "y = z"
    "understandsEquality novice \<and> \<not> understandsIncorporeal novice"
  shows "(x = y \<and> x - k = y - k) \<and> \<not> (\<forall> p. understandsEquality p \<longrightarrow> understandsIncorporeal p)"
  using assms by blast

lemma sharing_one_root_of_practical_judgment_does_not_make_an_unregulated_urge_equivalent_to_a_good_which_reason_recognizes:
  fixes fitting excessive :: "'g"
    and arises regulated included :: "'g \<Rightarrow> bool"
  assumes "arises fitting \<and> arises excessive"
    "regulated fitting \<and> \<not> regulated excessive"
    "\<forall> g. arises g \<longrightarrow> (included g \<longleftrightarrow> regulated g)"
  shows "(included fitting \<and> \<not> included excessive) \<and> fitting \<noteq> excessive \<and> \<not> (\<forall> g. arises g \<longrightarrow> included g)"
  using assms by blast

lemma johns_example_of_the_brightness_of_steel_allows_equal_natural_endowment_with_different_degrees_of_manifest_exercise:
  fixes steel :: "'s"
    and first after :: "'t"
    and brightBynature obscured shines :: "'s \<Rightarrow> 't \<Rightarrow> bool"
    and given useOf :: "'t \<Rightarrow> nat"
  assumes "\<forall> t. brightBynature steel t"
    "obscured steel first \<and> \<not> obscured steel after"
    "\<forall> t. shines steel t \<longleftrightarrow> brightBynature steel t \<and> \<not> obscured steel t"
    "given first = given after"
    "useOf first \<noteq> useOf after"
  shows "(\<not> shines steel first \<and> shines steel after) \<and> (given first = given after \<and> useOf first \<noteq> useOf after) \<and> \<not> (\<forall> x y. given x = given y \<longrightarrow> useOf x = useOf y)"
  using assms by blast

lemma hearing_the_good_news_without_heeding_it_in_romans_does_not_show_that_every_hearer_lacks_a_naturally_known_norm:
  fixes hearer :: "'p"
    and heard heeded recognizes :: "'p \<Rightarrow> bool"
  assumes "heard hearer"
    "\<not> heeded hearer"
    "\<forall> p. recognizes p"
  shows "(heard hearer \<and> \<not> heeded hearer \<and> recognizes hearer) \<and> \<not> (\<forall> p. heard p \<longrightarrow> heeded p) \<and> \<not> (\<forall> p. recognizes p \<longrightarrow> heeded p)"
  using assms by blast

lemma different_knowledge_of_a_triangles_angle_sum_and_different_verdicts_on_returning_a_deposit_are_two_distinct_kinds_of_variation:
  fixes geometer novice :: "'p"
    and usual harmfulCase :: "'c"
    and knowsAngleSum :: "'p \<Rightarrow> bool"
    and deposit harmful due underReason :: "'c \<Rightarrow> bool"
  assumes "knowsAngleSum geometer \<and> \<not> knowsAngleSum novice"
    "deposit usual \<and> due usual"
    "deposit harmfulCase \<and> harmful harmfulCase"
    "\<forall> c. harmful c \<longrightarrow> \<not> due c"
    "\<forall> c. underReason c"
  shows "(geometer \<noteq> novice \<and> (\<exists> p. \<not> knowsAngleSum p)) \<and> (due usual \<and> \<not> due harmfulCase \<and> underReason harmfulCase) \<and> \<not> (\<forall> c. deposit c \<longrightarrow> due c)"
proof -
 have h: "underReason harmfulCase \<and> \<not> (\<forall>c. deposit c \<longrightarrow> due c)" by (rule an_exception_to_the_ordinary_rule_of_returning_a_deposit_leaves_the_requirement_of_rational_action_in_force[where uncommon=harmfulCase and harmful=harmful and due=due and deposit=deposit and subjectToReason=underReason, OF conjunct1[OF assms(3)] conjunct2[OF assms(3)] assms(4-5)])
 from h assms show ?thesis by blast
qed

lemma aristotles_right_hand_example_distinguishes_a_natural_preponderance_from_the_impossibility_of_acquiring_equal_use:
  fixes before trained :: "'t"
    and rightSkill leftSkill :: "'t \<Rightarrow> nat"
  assumes "leftSkill before < rightSkill before"
    "leftSkill trained = rightSkill trained"
  shows "(leftSkill before \<noteq> rightSkill before \<and> leftSkill trained = rightSkill trained) \<and> before \<noteq> trained \<and> \<not> (\<forall> t. leftSkill t < rightSkill t)"
  using assms by (metis less_irrefl)

lemma the_two_glosses_on_sirachs_law_of_life_share_the_ends_of_love_while_the_written_law_has_a_distinct_corrective_office:
  fixes natural written :: "'l"
    and directsGod directsNeighbor correctsConduct restores :: "'l \<Rightarrow> bool"
  assumes "directsGod natural \<and> directsNeighbor natural"
    "\<forall> p. p = written \<longrightarrow> (directsGod p \<longleftrightarrow> directsGod natural) \<and> (directsNeighbor p \<longleftrightarrow> directsNeighbor natural)"
    "correctsConduct written \<and> restores written"
    "\<not> restores natural"
  shows "(directsGod written \<and> directsNeighbor written \<and> correctsConduct written) \<and> written \<noteq> natural \<and> \<not> (\<forall> p. directsGod p \<longrightarrow> restores p)"
  using assms by blast

lemma hoseas_taking_of_gomer_as_wife_is_distinguished_from_a_case_in_which_the_woman_is_already_anothers_wife:
  fixes gomer other :: "'p"
    and takenAsWife alreadyAnother adultery :: "'p \<Rightarrow> bool"
  assumes "takenAsWife gomer"
    "\<not> alreadyAnother gomer"
    "alreadyAnother other"
    "\<forall> p. adultery p \<longrightarrow> alreadyAnother p"
  shows "(takenAsWife gomer \<and> \<not> adultery gomer) \<and> gomer \<noteq> other \<and> \<not> (\<forall> p. takenAsWife p \<longrightarrow> adultery p)"
  using assms by blast

lemma an_initial_absence_of_private_assignment_can_be_preserved_as_a_historical_claim_when_particular_goods_are_subsequently_assigned:
  fixes first later :: "'t"
    and garment :: "'g"
    and assigned :: "'t \<Rightarrow> 'g \<Rightarrow> bool"
    and forbids :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. \<not> assigned first g"
    "assigned later garment"
    "\<not> forbids garment"
  shows "(\<not> assigned first garment \<and> assigned later garment \<and> first \<noteq> later) \<and> \<not> (\<forall> g. (\<not> assigned first g) \<longrightarrow> forbids g)"
  using assms by blast

lemma a_retained_practical_principle_can_be_available_to_two_people_while_passion_obstructs_its_application_in_one:
  fixes continent yielding :: "'p"
    and reason pleasure :: "'r"
    and held applies :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and acts :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. held p reason \<and> held p pleasure"
    "applies continent reason"
    "applies yielding pleasure"
    "\<forall> p. applies p reason \<longrightarrow> \<not> acts p"
    "\<forall> p. applies p pleasure \<longrightarrow> acts p"
  shows "(held yielding reason \<and> acts yielding \<and> \<not> applies yielding reason) \<and> (held continent reason \<and> \<not> acts continent) \<and> \<not> (\<forall> p. held p reason \<longrightarrow> applies p reason)"
proof -
 note h = the_continent_and_incontinent_agents_can_have_the_same_two_available_rules_while_applying_different_ones_in_their_contrary_choices[where continent=continent and yielding=yielding and reason=reason and pleasure=pleasure and available=held and applies=applies and acts=acts, OF assms(1-5)]
 from h assms(4) show ?thesis by blast
qed

lemma the_first_practical_precept_does_not_make_everything_someone_desires_an_action_that_should_be_pursued:
  fixes trueGood apparentGood :: "'g"
    and wanted perceivedAsGood recognized avoid pursue :: "'g \<Rightarrow> bool"
  assumes "wanted trueGood \<and> wanted apparentGood"
    "\<forall> g. wanted g \<longrightarrow> perceivedAsGood g"
    "recognized trueGood \<and> avoid apparentGood"
    "\<forall> g. recognized g \<longrightarrow> pursue g"
    "\<forall> g. avoid g \<longrightarrow> \<not> pursue g"
  shows "(perceivedAsGood trueGood \<and> pursue trueGood) \<and> (perceivedAsGood apparentGood \<and> \<not> pursue apparentGood) \<and> \<not> (\<forall> g. perceivedAsGood g \<longrightarrow> pursue g)"
  using assms by blast

lemma two_independent_requirements_on_the_return_of_a_deposit_can_each_fail_where_the_other_is_satisfied:
  fixes noCaution wrongManner ordinary :: "'c"
    and safe manner :: "'c \<Rightarrow> bool"
  assumes "\<not> safe noCaution \<and> manner noCaution"
    "safe wrongManner \<and> \<not> manner wrongManner"
    "safe ordinary \<and> manner ordinary"
  shows "(\<not> (safe noCaution \<and> manner noCaution) \<and> \<not> (safe wrongManner \<and> manner wrongManner)) \<and> noCaution \<noteq> wrongManner \<and> (\<exists> c. safe c \<and> manner c)"
  using assms by blast

lemma augustines_two_descriptions_of_the_law_condemning_the_theft_support_the_known_prohibition_even_when_the_possessive_is_omitted:
  fixes full abridged :: "'w"
    and theft :: "'a"
    and namesDivine namesInward :: "'w \<Rightarrow> bool"
    and condemns :: "'w \<Rightarrow> 'a \<Rightarrow> bool"
    and committed disapproved :: "'a \<Rightarrow> bool"
  assumes "namesDivine full \<and> namesInward full"
    "namesInward abridged"
    "\<forall> w. namesInward w \<longrightarrow> condemns w theft"
    "committed theft"
    "disapproved theft"
  shows "(condemns full theft \<and> condemns abridged theft) \<and> (committed theft \<and> disapproved theft) \<and> \<not> (\<forall> a. committed a \<longrightarrow> \<not> disapproved a)"
  using assms by blast

lemma the_exception_that_defeats_unqualified_restitution_does_not_remove_the_common_practical_principle_even_in_that_exception:
  fixes ordinary impeded :: "'c"
    and deposit harmful due underReason :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. underReason c"
    "deposit ordinary \<and> due ordinary"
    "deposit impeded \<and> harmful impeded"
    "\<forall> c. harmful c \<longrightarrow> \<not> due c"
  shows "(underReason ordinary \<and> underReason impeded) \<and> (due ordinary \<and> \<not> due impeded) \<and> \<not> (\<forall> c. deposit c \<longrightarrow> due c)"
proof -
 have h: "underReason impeded \<and> \<not> (\<forall>c. deposit c \<longrightarrow> due c)" by (rule an_exception_to_the_ordinary_rule_of_returning_a_deposit_leaves_the_requirement_of_rational_action_in_force[where uncommon=impeded and deposit=deposit and harmful=harmful and due=due and subjectToReason=underReason, OF conjunct1[OF assms(3)] conjunct2[OF assms(3)] assms(4) assms(1)])
 from h assms show ?thesis by blast
qed

end
