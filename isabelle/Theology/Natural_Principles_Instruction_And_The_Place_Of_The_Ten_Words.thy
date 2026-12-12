theory Natural_Principles_Instruction_And_The_Place_Of_The_Ten_Words
  imports Moral_Decalogue Judicial_Determination_The_Language_Of_Commands_And_Temporal_Promises
begin

lemma the_discipline_mentioned_in_sirach_excludes_natural_law_only_if_what_has_a_natural_ground_can_never_be_learned:
  fixes learnedCase :: "'p"
    and learned natural :: "'p \<Rightarrow> bool"
  assumes "learned learnedCase"
    "\<forall> p. natural p \<longrightarrow> \<not> learned p"
  shows "\<not> natural learnedCase"
  using assms by blast

lemma divergent_local_practices_show_that_some_morally_relevant_institutions_are_not_universal_without_settling_the_status_of_moral_precepts_strictly_so_called:
  fixes first second :: "'c"
    and practice :: "'a"
    and enjoins :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and morallyRelevant :: "'a \<Rightarrow> bool"
  assumes "enjoins first practice \<and> \<not> enjoins second practice"
    "morallyRelevant practice"
  shows "(\<exists> a. morallyRelevant a \<and> \<not> (\<forall> c. enjoins c a)) \<and> first \<noteq> second"
  using assms by metis

lemma faith_working_through_love_excludes_every_natural_ground_of_the_resulting_moral_duty_only_if_grounds_cannot_be_shared:
  fixes act :: "'p"
    and promptedByFaith moral naturallyGrounded :: "'p \<Rightarrow> bool"
  assumes "promptedByFaith act \<and> moral act"
    "\<forall> p. promptedByFaith p \<longrightarrow> \<not> naturallyGrounded p"
  shows "\<exists> p. moral p \<and> \<not> naturallyGrounded p"
  using assms by blast

lemma the_gentiles_of_romans_can_perform_a_moral_duty_by_nature_without_having_received_the_written_code:
  fixes gentile :: "'p"
    and duty :: "'a"
    and hasCode :: "'p \<Rightarrow> bool"
    and byNature does :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and moral :: "'a \<Rightarrow> bool"
  assumes "\<not> hasCode gentile \<and> byNature gentile duty"
    "moral duty"
    "\<forall> p a. byNature p a \<longrightarrow> does p a"
  shows "(moral duty \<and> does gentile duty \<and> \<not> hasCode gentile) \<and> \<not> (\<forall> p a. does p a \<longrightarrow> moral a \<longrightarrow> hasCode p)"
  using assms by blast

lemma honor_to_parents_respect_for_old_age_and_the_instruction_of_faith_show_three_modes_of_reaching_moral_judgment:
  fixes honorParents respectAge divineName :: "'p"
    and reasonable natural needsTeaching evident needsRevelation :: "'p \<Rightarrow> bool"
  assumes "reasonable honorParents \<and> reasonable respectAge \<and> reasonable divineName"
    "\<forall> p. reasonable p \<longrightarrow> natural p"
    "evident honorParents"
    "needsTeaching respectAge"
    "\<forall> p. needsTeaching p \<longrightarrow> \<not> evident p"
    "needsRevelation divineName"
  shows "(natural honorParents \<and> evident honorParents) \<and> (natural respectAge \<and> \<not> evident respectAge) \<and> (natural divineName \<and> needsRevelation divineName)"
proof -
  have age: "reasonable respectAge" using assms(1) by blast
  note middle = naturally_grounded_moral_judgment_can_require_teaching[where p=respectAge and rationalGood=reasonable and naturalPrecept=natural and needsTeaching=needsTeaching and immediatelyObvious=evident, OF age assms(2,4,5)]
  from middle assms(1-3,6) show ?thesis by blast
qed

lemma the_psalters_name_justifications_confines_commands_to_one_virtue_only_if_fulfilment_of_justice_always_names_the_acts_proper_virtue:
  fixes commanded calledJustification properToJustice :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. commanded a \<longrightarrow> calledJustification a"
    "\<forall> a. calledJustification a \<longrightarrow> properToJustice a"
  shows "\<forall> a. commanded a \<longrightarrow> properToJustice a"
  using assms by blast

lemma obedience_to_god_can_make_the_fulfilment_of_an_act_of_another_virtue_just_in_a_further_respect:
  fixes act :: "'a"
    and commanded fulfills otherVirtue obeysGod justInObedience :: "'a \<Rightarrow> bool"
  assumes "commanded act \<and> fulfills act \<and> otherVirtue act"
    "\<forall> a. commanded a \<longrightarrow> fulfills a \<longrightarrow> obeysGod a"
    "\<forall> a. obeysGod a \<longrightarrow> justInObedience a"
  shows "otherVirtue act \<and> justInObedience act"
  using assms by blast

lemma reserving_all_debt_to_interpersonal_justice_would_exclude_other_virtues_from_the_preceptive_order:
  fixes precept due interpersonal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. precept a \<longrightarrow> due a"
    "\<forall> a. due a \<longrightarrow> interpersonal a"
  shows "\<forall> a. precept a \<longrightarrow> interpersonal a"
  using assms by blast

lemma the_subordination_of_an_inferior_power_to_reason_gives_a_sense_of_debt_without_an_interpersonal_creditor:
  fixes act :: "'a"
    and lowerObeysReason owesToReason interpersonal :: "'a \<Rightarrow> bool"
  assumes "lowerObeysReason act"
    "\<forall> a. lowerObeysReason a \<longrightarrow> owesToReason a"
    "\<not> interpersonal act"
  shows "(owesToReason act \<and> \<not> interpersonal act) \<and> \<not> (\<forall> a. owesToReason a \<longrightarrow> interpersonal a)"
  using assms by blast

lemma the_common_end_of_every_law_restricts_it_to_justice_only_if_every_community_has_the_same_interpersonal_form:
  fixes required concernsCommon externallyJust :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. required a \<longrightarrow> concernsCommon a"
    "\<forall> a. concernsCommon a \<longrightarrow> externallyJust a"
  shows "\<forall> a. required a \<longrightarrow> externallyJust a"
  using assms by blast

lemma ambroses_account_of_transgression_reaches_an_additional_virtue_through_the_wrong_that_opposes_its_act:
  fixes virtue :: "'v"
    and wrong :: "'a"
    and opposed :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and sin forbidden :: "'a \<Rightarrow> bool"
  assumes "opposed wrong virtue \<and> sin wrong"
    "\<forall> a. sin a \<longrightarrow> forbidden a"
  shows "\<exists> a. opposed a virtue \<and> forbidden a"
  using assms by blast

lemma the_two_great_commands_are_counterexamples_to_reduction_to_the_ten_only_if_reduction_requires_explicit_membership:
  fixes love :: "'p"
    and moral explicitInTen relatedToTen :: "'p \<Rightarrow> bool"
  assumes "moral love \<and> \<not> explicitInTen love"
    "\<forall> p. relatedToTen p \<longrightarrow> explicitInTen p"
  shows "\<not> (\<forall> p. moral p \<longrightarrow> relatedToTen p)"
  using assms by blast

lemma the_great_love_commands_can_ground_the_ten_and_a_further_moral_duty_can_follow_from_a_command_of_the_ten:
  fixes love word further :: "'p"
    and derives :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and member :: "'p \<Rightarrow> bool"
  assumes "derives love word"
    "derives word further"
    "\<forall> p q r. derives p q \<longrightarrow> derives q r \<longrightarrow> derives p r"
    "member word \<and> \<not> member love"
  shows "(derives love further \<and> member word \<and> \<not> member love) \<and> \<not> (\<forall> p q. derives p q \<longrightarrow> member p)"
proof -
  note trans = the_decalogue_mediates_two_orders_of_inference[where entails=derives and first=love and command=word and conclusion=further, OF assms(1-3)]
  from trans assms(1,4) show ?thesis by blast
qed

lemma the_sabbath_objection_against_moral_reduction_needs_every_aspect_of_that_command_to_be_purely_ceremonial:
  fixes sabbath :: "'p"
    and exclusivelyCeremonial groundsMoral :: "'p \<Rightarrow> bool"
  assumes "exclusivelyCeremonial sabbath"
    "\<forall> p. exclusivelyCeremonial p \<longrightarrow> \<not> groundsMoral p"
  shows "\<not> groundsMoral sabbath"
  using assms by blast

lemma reserving_time_for_divine_things_and_prescribing_a_specific_day_supply_different_respects_of_one_sabbath_command:
  fixes worship specifiedDay :: "'r"
    and moral ceremonialDetermination :: "'r \<Rightarrow> bool"
  assumes "moral worship"
    "ceremonialDetermination specifiedDay"
    "\<not> ceremonialDetermination worship"
  shows "(moral worship \<and> ceremonialDetermination specifiedDay) \<and> worship \<noteq> specifiedDay"
  using assms by metis

lemma the_presence_of_acts_of_justice_among_the_ten_excludes_other_virtues_only_if_every_deduction_preserves_the_immediate_virtue_of_its_premise:
  fixes other :: "'p"
    and inTen concerningJustice derivedFromTen moral :: "'p \<Rightarrow> bool"
  assumes "moral other \<and> \<not> concerningJustice other"
    "\<forall> p. inTen p \<longrightarrow> concerningJustice p"
    "(\<forall> p. inTen p \<longrightarrow> concerningJustice p) \<longrightarrow> (\<forall> p. derivedFromTen p \<longrightarrow> concerningJustice p)"
  shows "\<not> (\<forall> p. moral p \<longrightarrow> derivedFromTen p)"
  using assms by blast

lemma the_obviousness_of_interpersonal_debt_can_explain_its_place_in_the_elementary_commands_without_excluding_less_obvious_debts_from_morality:
  fixes civil inward :: "'p"
    and owed readilySeen firstElements :: "'p \<Rightarrow> bool"
  assumes "owed civil \<and> owed inward"
    "readilySeen civil \<and> \<not> readilySeen inward"
    "\<forall> p. firstElements p \<longrightarrow> readilySeen p"
  shows "(owed civil \<and> readilySeen civil) \<and> (owed inward \<and> \<not> firstElements inward) \<and> \<not> (\<forall> p. owed p \<longrightarrow> firstElements p)"
  using assms by blast

lemma the_gloss_on_the_beatitudes_uses_mosess_later_specification_as_an_analogy_of_a_general_heading_and_its_exposition:
  fixes word particularCase :: "'p"
    and inTen statedLater :: "'p \<Rightarrow> bool"
    and explains :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "inTen word \<and> statedLater particularCase"
    "explains particularCase word"
    "\<not> statedLater word"
  shows "(inTen word \<and> explains particularCase word) \<and> word \<noteq> particularCase"
  using assms by metis

end
