theory Consent_To_Injustice_And_The_Relative_Gravity_Of_Anger_Disputed
  imports The_Anger_Of_Matthew_And_The_Order_Of_Voluntary_Passion_Disputed
begin

lemma jobs_warning_about_the_spiritual_death_of_the_fool_is_not_a_universal_claim_about_anger:
  fixes angry spiritualDeath :: "'p \<Rightarrow> bool"
    and fool other :: "'p"
  assumes "angry fool \<and> spiritualDeath fool"
    "angry other \<and> \<not> spiritualDeath other"
  shows "(\<exists> p. angry p \<and> spiritualDeath p) \<and> \<not> (\<forall> p. angry p \<longrightarrow> spiritualDeath p)"
  using assms by blast

lemma the_gloss_on_judgment_council_and_gehenna_ranks_the_cases_brought_under_its_judicial_reading:
  fixes angry underJudgment eternal mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. angry a \<longrightarrow> underJudgment a"
    "\<forall> a. underJudgment a \<longrightarrow> eternal a"
    "\<forall> a. eternal a \<longrightarrow> mortal a"
  shows "\<forall> a. angry a \<longrightarrow> mortal a"
  using assms by blast

lemma jeromes_argument_applies_where_the_angry_intention_in_fact_opposes_neighbor_love:
  fixes willsGraveInjustice contraryToCharity mortal :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "willsGraveInjustice act"
    "\<forall> a. willsGraveInjustice a \<longrightarrow> contraryToCharity a"
    "\<forall> a. contraryToCharity a \<longrightarrow> mortal a"
  shows "mortal act"
  by (rule unjust_intention_and_excessive_intensity_supply_different_grounds_of_gravity[where willsGraveInjustice=willsGraveInjustice and contraryToCharity=contraryToCharity and gravelyDisordered=mortal and response=act, OF assms])

lemma the_psalm_gloss_allows_an_incomplete_movement_short_of_full_mortal_imputation:
  fixes graveKind deliberate fullyMortal :: "'a \<Rightarrow> bool"
    and initialMovement :: "'a"
  assumes "graveKind initialMovement"
    "\<not> deliberate initialMovement"
    "\<forall> a. fullyMortal a \<longrightarrow> deliberate a"
  shows "graveKind initialMovement \<and> \<not> fullyMortal initialMovement"
  by (rule lack_of_deliberation_prevents_full_mortal_imputation[where graveKind=graveKind and deliberate=deliberate and fullyMortal=fullyMortal and a=initialMovement, OF assms])

lemma jobs_warning_can_concern_a_causal_course_from_unrestrained_anger_to_a_further_grave_fault:
  fixes unrestrained grave :: "'e \<Rightarrow> bool"
    and leadsTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and first later :: "'e"
  assumes "unrestrained first"
    "leadsTo first later"
    "grave later"
    "first \<noteq> later"
  shows "\<exists> a b. unrestrained a \<and> leadsTo a b \<and> grave b \<and> a \<noteq> b"
  using assms by blast

lemma the_reading_of_matthew_adds_rational_consent_to_a_desire_for_serious_injury:
  fixes graveObject consents willsGraveInjustice opposed mortal :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "graveObject episode"
    "consents episode"
    "\<forall> a. graveObject a \<longrightarrow> consents a \<longrightarrow> willsGraveInjustice a"
    "\<forall> a. willsGraveInjustice a \<longrightarrow> opposed a"
    "\<forall> a. opposed a \<longrightarrow> mortal a"
  shows "mortal episode"
proof -
  have consent: "willsGraveInjustice episode" using assms(1-3) by blast
  show ?thesis by (rule unjust_intention_and_excessive_intensity_supply_different_grounds_of_gravity[where willsGraveInjustice=willsGraveInjustice and contraryToCharity=opposed, OF consent assms(4-5)])
qed

lemma the_conditional_link_between_anger_opposed_to_charity_and_mortal_fault_leaves_other_anger_open:
  fixes anger contrary mortal :: "'a \<Rightarrow> bool"
    and zeal fault :: "'a"
  assumes "anger zeal \<and> \<not> mortal zeal"
    "contrary fault"
    "\<forall> a. contrary a \<longrightarrow> mortal a"
  shows "mortal fault \<and> \<not> (\<forall> a. anger a \<longrightarrow> mortal a)"
  using assms by blast

lemma the_conspicuousness_of_an_angry_expression_does_not_supply_the_unqualified_order_of_faults:
  fixes moreVisible moreGrave :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and anger hatred :: "'a"
  assumes "moreVisible anger hatred"
    "\<not> moreGrave anger hatred"
  shows "\<not> (\<forall> a b. moreVisible a b \<longrightarrow> moreGrave a b)"
  using assms by blast

lemma a_passion_may_severely_disturb_free_judgment_without_that_single_effect_furnishing_an_absolute_ranking:
  fixes agitated sensoryImpediment freeJudgment :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "agitated person"
    "\<forall> p. agitated p \<longrightarrow> sensoryImpediment p"
    "\<forall> p. freeJudgment p \<longrightarrow> \<not> sensoryImpediment p"
  shows "\<not> freeJudgment person"
  by (rule anger_can_disturb_judgment_indirectly[where disturbed=agitated and sensoryImpediment=sensoryImpediment and judgesFreely=freeJudgment and p=person, OF assms])

lemma that_one_grave_effect_can_follow_anger_does_not_show_that_it_has_no_other_source:
  fixes canIssueIn :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and anger hatred :: "'p"
    and graveHarm :: "'e"
  assumes "canIssueIn anger graveHarm"
    "canIssueIn hatred graveHarm"
    "anger \<noteq> hatred"
  shows "\<not> (\<forall> p q e. canIssueIn p e \<longrightarrow> canIssueIn q e \<longrightarrow> p = q)"
  using assms by blast

lemma augustines_warning_about_anger_growing_into_hatred_presupposes_distinct_objects_of_intention:
  fixes asEvil asJust unqualified :: "'a \<Rightarrow> bool"
    and hatred anger :: "'a"
  assumes "asEvil hatred"
    "asJust anger"
    "\<forall> a. asEvil a \<longrightarrow> unqualified a"
    "\<forall> a. asJust a \<longrightarrow> \<not> unqualified a"
  shows "hatred \<noteq> anger"
  by (rule hatred_and_anger_differ_in_formal_reason[where asEvil=asEvil and asJust=asJust and withoutQualification=unqualified and hatred=hatred and anger=anger, OF assms])

lemma chrysostoms_description_applies_to_exterior_gestures_as_a_measure_in_its_own_right:
  fixes moreVehement graverObject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and angry hateful :: "'a"
  assumes "moreVehement angry hateful"
    "graverObject hateful angry"
    "\<forall> x y. graverObject x y \<longrightarrow> \<not> graverObject y x"
  shows "moreVehement angry hateful \<and> \<not> graverObject angry hateful"
  using assms by blast

lemma the_objection_from_impairment_of_reason_evaluates_the_impetus_and_not_the_desired_end:
  fixes justObject undueIntensity wellOrdered :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "justObject episode"
    "undueIntensity episode"
    "\<forall> a. wellOrdered a \<longrightarrow> \<not> undueIntensity a"
  shows "\<not> (\<forall> a. justObject a \<longrightarrow> wellOrdered a)"
  by (rule a_just_object_does_not_by_itself_secure_a_due_mode_of_anger[where justObject=justObject and undueIntensity=undueIntensity and entirelyWellOrdered=wellOrdered and response=episode, OF assms])

lemma the_same_serious_harm_is_compatible_with_different_intended_ends_and_a_distinct_ranking_by_object:
  fixes canYield :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and graverByObject :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and hatred envy anger :: "'p"
    and loss :: "'e"
  assumes "canYield hatred loss \<and> canYield anger loss"
    "graverByObject hatred envy"
    "graverByObject envy anger"
    "\<forall> x y z. graverByObject x y \<longrightarrow> graverByObject y z \<longrightarrow> graverByObject x z"
  shows "canYield hatred loss \<and> canYield anger loss \<and> graverByObject hatred anger"
  using assms by blast

end
