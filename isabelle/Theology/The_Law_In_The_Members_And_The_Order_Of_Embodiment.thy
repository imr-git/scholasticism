theory The_Law_In_The_Members_And_The_Order_Of_Embodiment
  imports Origin_Imitation_And_The_Common_Nature Moral_Original_Subject Equal_Loss_Of_Justice_And_Unequal_Strength_Of_Desire
begin

lemma pauls_law_in_the_members_implies_a_bodily_subject_of_fault_only_if_the_site_of_resistance_is_also_the_site_of_liability:
  fixes flesh :: "'b"
    and resists rooted thereIsFault :: "'b \<Rightarrow> bool"
  assumes "resists flesh"
    "\<forall> b. resists b \<longrightarrow> rooted b"
    "\<forall> b. rooted b \<longrightarrow> thereIsFault b"
  shows "thereIsFault flesh"
  using assms by blast

lemma augustines_later_reading_of_romans_seven_allows_a_redeemed_person_to_speak_of_a_law_in_the_members_without_renewed_liability:
  fixes deed inclination :: "'c"
    and active liable experiencedByRedeemed :: "'c \<Rightarrow> bool"
  assumes "\<not> active deed"
    "liable deed"
    "active inclination"
    "\<not> liable inclination"
    "\<forall> x. active x \<longrightarrow> \<not> liable x \<longrightarrow> experiencedByRedeemed x"
  shows "(\<exists> x. experiencedByRedeemed x \<and> active x \<and> \<not> liable x) \<and> \<not> (\<forall> x. active x \<longleftrightarrow> liable x)"
proof -
 note r = augustines_release_of_liability_while_weakness_remains_limits_the_identity_language_of_the_counterauthority[where deed=deed and inclination=inclination and active=active and liable=liable, OF assms(1-4)]
 from r assms(5) show ?thesis by blast
qed

lemma the_rule_illustrated_by_fire_and_heated_water_would_assign_the_principal_place_of_fault_to_the_flesh_if_every_contributing_cause_obeyed_it:
  fixes fire water flesh soul :: "'e"
    and causes exceeds :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causes fire water"
    "causes flesh soul"
    "\<forall> x y. causes x y \<longrightarrow> exceeds x y"
  shows "exceeds fire water \<and> exceeds flesh soul"
  using assms by blast

lemma an_instrument_that_transmits_an_effect_need_not_possess_the_perfection_of_the_principal_cause_more_fully_than_its_recipient:
  fixes adam seed child :: "'e"
    and actsAsInstrument principal exceeds :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "actsAsInstrument seed child"
    "principal adam child"
    "\<not> principal seed child"
    "\<forall> x y. principal x y \<longrightarrow> exceeds x y"
  shows "(exceeds adam child \<and> \<not> principal seed child) \<and> \<not> (\<forall> x y. actsAsInstrument x y \<longrightarrow> principal x y)"
  using assms by blast

lemma limiting_inheritance_to_what_was_seminally_present_would_exclude_the_soul_only_if_such_presence_were_required_of_the_subject_itself:
  fixes flesh soul :: "'s"
    and seminis bears :: "'s \<Rightarrow> bool"
  assumes "seminis flesh"
    "\<not> seminis soul"
    "\<forall> p. bears p \<longrightarrow> seminis p"
  shows "seminis flesh \<and> \<not> bears soul"
  using assms by blast

lemma the_preparation_of_matter_for_the_rational_soul_distinguishes_dispositive_ancestry_from_direct_production_of_the_soul:
  fixes origin :: "'c"
    and child :: "'p"
    and generates prepares directlyProduces :: "'c \<Rightarrow> 'p \<Rightarrow> bool"
    and receives :: "'p \<Rightarrow> bool"
  assumes "generates origin child"
    "\<forall> c p. generates c p \<longrightarrow> prepares c p"
    "\<not> directlyProduces origin child"
    "\<forall> c p. generates c p \<longrightarrow> prepares c p \<longrightarrow> receives p"
  shows "(prepares origin child \<and> \<not> directlyProduces origin child) \<and> \<not> (\<forall> c p. prepares c p \<longrightarrow> directlyProduces c p)"
proof -
 note r = a_moving_cause_can_dispose_toward_a_rational_soul_without_producing_that_soul[where origin=origin and child=child and generates=generates and prepares=prepares and directlyCausesSoul=directlyProduces and receivesHumannature=receives, OF assms]
 from r assms(3) show ?thesis by blast
qed

lemma the_creation_objection_requires_the_fault_of_a_created_soul_to_be_attributable_to_its_creator_by_the_same_explanation_as_its_existence:
  fixes creator :: "'a"
    and soul :: "'s"
    and creates causesDefect :: "'a \<Rightarrow> 's \<Rightarrow> bool"
    and affected :: "'s \<Rightarrow> bool"
  assumes "creates creator soul"
    "affected soul"
    "\<forall> a s. creates a s \<longrightarrow> affected s \<longrightarrow> causesDefect a s"
  shows "causesDefect creator soul"
  using assms by blast

lemma the_distinction_of_what_was_created_from_what_was_acquired_survives_the_union_of_the_soul_with_a_body_of_the_affected_nature:
  fixes union fault :: "'f"
    and instituted continued disordered joinedWith :: "'f \<Rightarrow> bool"
  assumes "instituted union"
    "\<forall> x. instituted x \<longrightarrow> continued x"
    "\<forall> x. instituted x \<longrightarrow> \<not> disordered x"
    "disordered fault"
    "joinedWith fault"
  shows "(continued union \<and> joinedWith fault \<and> \<not> instituted fault) \<and> \<not> (\<forall> x. joinedWith x \<longrightarrow> instituted x)"
proof -
 note r = continuing_to_create_a_human_nature_does_not_make_its_acquired_fault_part_of_the_original_institution[where soulBodyUnion=union and fault=fault and instituted=instituted and continued=continued and disordered=disordered, OF assms(1-4)]
 from r assms(5) show ?thesis by blast
qed

lemma the_precious_liquid_objection_raises_a_question_about_foreseen_placement_even_after_the_origin_of_the_fault_has_been_distinguished_from_creation:
  fixes embody :: "'a"
    and createsFault joinsForeknown passesOrigin satisfiesBoth :: "'a \<Rightarrow> bool"
  assumes "\<not> createsFault embody"
    "joinsForeknown embody"
    "\<forall> a. passesOrigin a \<longleftrightarrow> \<not> createsFault a"
    "\<forall> a. satisfiesBoth a \<longleftrightarrow> (\<not> createsFault a \<and> \<not> joinsForeknown a)"
  shows "(passesOrigin embody \<and> \<not> satisfiesBoth embody) \<and> \<not> (\<forall> a. passesOrigin a \<longrightarrow> satisfiesBoth a)"
by (rule hughs_question_about_placing_the_soul_where_a_defect_will_arise_survives_the_denial_of_creating_the_defect[where embody=embody and createsFault=createsFault and joinsUnderForeseenNecessity=joinsForeknown and passesOriginTest=passesOrigin and passesBothTests=satisfiesBoth, OF assms])

lemma the_continued_order_of_embodiment_and_the_possibility_of_rescue_answer_separate_premises_of_the_precious_vessel_objection:
  fixes union fault :: "'f"
    and instituted continued disordered foreseen mustCease :: "'f \<Rightarrow> bool"
    and rescue canEscape inevitable :: "bool"
  assumes "instituted union"
    "\<forall> x. instituted x \<longrightarrow> continued x"
    "\<forall> x. instituted x \<longrightarrow> \<not> disordered x"
    "disordered fault"
    "foreseen fault"
    "\<forall> x. instituted x \<longrightarrow> continued x \<longrightarrow> \<not> mustCease x"
    "rescue"
    "rescue \<longrightarrow> canEscape"
    "inevitable \<longrightarrow> \<not> canEscape"
  shows "(continued union \<and> \<not> mustCease union) \<and> (canEscape \<and> \<not> inevitable)"
proof -
 note r = a_foreseen_fault_in_the_continued_human_order_gives_no_unqualified_obligation_to_abandon_that_order[where union=union and fault=fault and instituted=instituted and continued=continued and disordered=disordered and foreseen=foreseen and mustCease=mustCease, OF assms(1-6)]
 from r assms(7-9) show ?thesis by blast
qed

lemma the_common_subject_required_by_virtue_and_its_opposite_limits_the_application_of_pauls_statement_about_the_good_absent_from_the_flesh:
  fixes flesh :: "'b"
    and capableVirtue subjectFault bodilyGood :: "'b \<Rightarrow> bool"
  assumes "\<not> capableVirtue flesh"
    "\<forall> b. subjectFault b \<longrightarrow> capableVirtue b"
    "bodilyGood flesh"
  shows "(bodilyGood flesh \<and> \<not> subjectFault flesh) \<and> \<not> (\<forall> b. bodilyGood b \<longrightarrow> capableVirtue b)"
  using assms by blast

lemma in_the_example_of_eating_moving_the_hand_and_mouth_can_be_voluntary_while_the_ensuing_digestive_operation_lacks_that_relation_to_the_will:
  fixes taking digesting :: "'e"
    and bodily governed instrument culpable :: "'e \<Rightarrow> bool"
  assumes "bodily taking \<and> bodily digesting"
    "governed taking \<and> \<not> governed digesting"
    "\<forall> e. bodily e \<longrightarrow> governed e \<longrightarrow> instrument e"
    "\<forall> e. culpable e \<longrightarrow> governed e"
  shows "(instrument taking \<and> \<not> culpable digesting) \<and> \<not> (\<forall> e. bodily e \<longrightarrow> governed e)"
  using assms by blast

end
