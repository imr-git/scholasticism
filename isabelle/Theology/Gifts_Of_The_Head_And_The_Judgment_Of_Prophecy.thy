theory Gifts_Of_The_Head_And_The_Judgment_Of_Prophecy
  imports Lombard_Fullness_And_Scope_Of_Wisdom_Arguments Participation_Virtue_And_The_Proper_Object_Of_Hope
begin

lemma understanding_the_gifts_only_as_supplies_for_deficiency_would_exclude_them_from_perfected_virtues:
  fixes virtue needsHelp giftAssists :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. virtue v \<longrightarrow> \<not> needsHelp v"
    "\<forall> v. giftAssists v \<longrightarrow> needsHelp v"
  shows "\<not> (\<exists> v. virtue v \<and> giftAssists v)"
  using assms by blast

lemma giving_to_others_would_exclude_reception_if_the_same_respect_always_governed_both:
  fixes gift :: "'g"
    and gives has lacks receives :: "'g \<Rightarrow> bool"
  assumes "gives gift"
    "\<forall> g. gives g \<longrightarrow> has g"
    "\<forall> g. receives g \<longrightarrow> lacks g"
    "\<forall> g. has g \<longrightarrow> \<not> lacks g"
  shows "\<not> receives gift"
  using assms by blast

lemma excluding_wisdom_and_counsel_from_the_blessed_requires_restricting_every_exercise_of_these_gifts_to_the_way:
  fixes counsel wisdom :: "'g"
    and intellectual held :: "'g \<Rightarrow> bool"
    and wayAlone inGlory :: "bool"
  assumes "intellectual counsel \<and> intellectual wisdom"
    "\<forall> g. intellectual g \<longrightarrow> held g \<longrightarrow> wayAlone"
    "inGlory"
    "inGlory \<longrightarrow> \<not> wayAlone"
  shows "\<not> held counsel \<and> \<not> held wisdom"
  using assms by blast

lemma the_seven_figures_in_isaiah_support_the_seven_gifts_only_under_the_glosss_correspondences:
  fixes represents :: "'w \<Rightarrow> 'g \<Rightarrow> bool"
    and takesHold :: "'w \<Rightarrow> bool"
    and belongsToChrist :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. \<exists> w. represents w g"
    "\<forall> w. takesHold w"
    "\<forall> w g. represents w g \<longrightarrow> takesHold w \<longrightarrow> belongsToChrist g"
  shows "\<forall> g. belongsToChrist g"
  using assms by blast

lemma possessing_the_wayfarers_knowledge_besides_vision_blocks_the_exclusion_of_every_wayfarers_gift:
  fixes christ :: "'p"
    and seesEnd knowsAsWayfarer :: "'p \<Rightarrow> bool"
  assumes "seesEnd christ"
    "knowsAsWayfarer christ"
  shows "(seesEnd christ \<and> knowsAsWayfarer christ) \<and> \<not> (\<forall> p. seesEnd p \<longrightarrow> \<not> knowsAsWayfarer p)"
  using assms by blast

lemma the_absence_of_hope_excludes_fear_only_if_possessing_the_lesser_requires_possessing_the_higher:
  fixes hope fear :: "'v"
    and outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and possessed :: "'v \<Rightarrow> bool"
  assumes "outranks hope fear"
    "\<forall> x y. outranks x y \<longrightarrow> possessed y \<longrightarrow> possessed x"
    "\<not> possessed hope"
  shows "\<not> possessed fear"
  using assms by blast

lemma excluding_both_separation_and_punishment_for_ones_own_sin_removes_the_two_evils_specified_in_the_objection:
  fixes gift separation punishment ownSin :: "bool"
  assumes "gift \<longrightarrow> separation \<or> punishment"
    "separation \<longrightarrow> ownSin"
    "punishment \<longrightarrow> ownSin"
    "\<not> ownSin"
  shows "\<not> gift"
  using assms by blast

lemma reading_first_john_as_excluding_every_kind_of_fear_would_exclude_the_gift_with_servile_fear:
  fixes gift :: "'f"
    and fear expelled :: "'f \<Rightarrow> bool"
    and perfectLove :: "bool"
  assumes "perfectLove"
    "\<forall> f. perfectLove \<longrightarrow> fear f \<longrightarrow> expelled f"
    "fear gift"
  shows "expelled gift"
  using assms by blast

lemma isaiahs_filling_by_the_spirit_of_fear_attributes_the_gift_without_naming_a_punishment_to_be_feared:
  fixes christ :: "'p"
    and filled possesses :: "'p \<Rightarrow> bool"
  assumes "filled christ"
    "\<forall> p. filled p \<longrightarrow> possesses p"
  shows "\<exists> p. filled p \<and> possesses p"
  using assms by blast

lemma particular_distribution_among_recipients_excludes_charisms_from_the_one_with_fullness_only_if_all_receipt_is_partial:
  fixes charism held :: "'g \<Rightarrow> bool"
    and onlyPartial full :: "bool"
  assumes "full"
    "full \<longrightarrow> \<not> onlyPartial"
    "\<forall> g. charism g \<longrightarrow> held g \<longrightarrow> onlyPartial"
  shows "\<not> (\<exists> g. charism g \<and> held g)"
  using assms by blast

lemma calling_christ_divine_power_and_wisdom_makes_the_charisms_due_only_if_that_entitlement_transfers_to_the_human_recipient:
  fixes divineWisdom dueToHuman freeGift :: "bool"
  assumes "divineWisdom"
    "divineWisdom \<longrightarrow> dueToHuman"
    "freeGift \<longrightarrow> \<not> dueToHuman"
  shows "\<not> freeGift"
  using assms by blast

lemma the_objection_about_tongues_requires_unreported_use_to_amount_to_absence_of_a_useful_gift:
  fixes tongues :: "'g"
    and held useful used narrated :: "'g \<Rightarrow> bool"
  assumes "\<not> narrated tongues"
    "\<forall> g. used g \<longrightarrow> narrated g"
    "\<forall> g. held g \<longrightarrow> useful g"
    "\<forall> g. useful g \<longrightarrow> used g"
  shows "\<not> held tongues"
  using assms by blast

lemma augustines_head_and_members_analogy_requires_a_corresponding_sense_for_each_gift_transferred_to_the_head:
  fixes corresponds :: "'g \<Rightarrow> 's"
    and inHead :: "'s \<Rightarrow> bool"
    and givenToChrist :: "'g \<Rightarrow> bool"
  assumes "\<forall> s. inHead s"
    "\<forall> g. inHead (corresponds g) \<longrightarrow> givenToChrist g"
  shows "\<forall> g. inHead (corresponds g) \<and> givenToChrist g"
  using assms by blast

lemma a_measured_share_in_a_gift_like_the_heads_can_be_real_while_the_gifts_differ_in_extent:
  fixes head member :: "'g"
    and like :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and measured :: "'g \<Rightarrow> bool"
    and enables :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "like member head"
    "measured member"
    "\<not> measured head"
    "\<forall> a. enables head a"
    "\<not> enables member work"
  shows "(like member head \<and> member \<noteq> head) \<and> (enables head work \<and> \<not> enables member work)"
proof -
  have h: "like member head \<and> member \<noteq> head" by (rule the_members_can_receive_similar_grace_without_possessing_the_heads_identical_gift[where head=head and members=member and like=like and measured=measured, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

lemma the_giver_of_grace_can_receive_it_in_another_nature_without_the_two_roles_becoming_incompatible:
  fixes divine human :: "'r"
    and giver receiver :: "'r \<Rightarrow> bool"
  assumes "giver divine"
    "receiver human"
    "\<forall> r. giver r \<longrightarrow> \<not> receiver r"
  shows "(giver divine \<and> receiver human) \<and> divine \<noteq> human"
  using assms by blast

lemma the_objection_from_numbers_excludes_prophecy_only_if_every_prophetic_knower_knows_obscurely:
  fixes christ :: "'p"
    and prophet obscure clear :: "'p \<Rightarrow> bool"
  assumes "clear christ"
    "\<forall> p. clear p \<longrightarrow> \<not> obscure p"
    "\<forall> p. prophet p \<longrightarrow> obscure p"
  shows "\<not> prophet christ"
  using assms by blast

lemma moses_is_a_prophet_in_deuteronomy_while_numbers_denies_the_enigmatic_mode_of_his_knowledge:
  fixes moses :: "'p"
    and prophet openly enigmatic :: "'p \<Rightarrow> bool"
  assumes "prophet moses"
    "openly moses"
    "\<forall> p. openly p \<longrightarrow> \<not> enigmatic p"
  shows "(prophet moses \<and> \<not> enigmatic moses) \<and> \<not> (\<forall> p. prophet p \<longrightarrow> enigmatic p)"
  using assms by blast

lemma prophecy_would_be_excluded_with_faith_if_the_announced_thing_had_to_be_remote_from_the_speakers_own_knowledge:
  fixes knows prophesies :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. knows x"
    "\<forall> x. prophesies x \<longrightarrow> \<not> knows x"
  shows "\<not> (\<exists> x. prophesies x)"
  using assms by blast

lemma ranking_every_prophet_below_an_angel_in_knowledge_would_conflict_with_limiting_christs_inferiority_to_suffering:
  fixes christ :: "'p"
    and prophet lowerInKnowledge :: "'p \<Rightarrow> bool"
  assumes "\<not> lowerInKnowledge christ"
    "\<forall> p. prophet p \<longrightarrow> lowerInKnowledge p"
  shows "\<not> prophet christ"
  using assms by blast

lemma the_rank_of_a_pure_wayfarer_cannot_be_extended_to_a_prophet_who_is_also_a_comprehensor:
  fixes christ :: "'p"
    and wayfarer comprehensor pureWayfarer :: "'p \<Rightarrow> bool"
  assumes "wayfarer christ \<and> comprehensor christ"
    "\<forall> p. pureWayfarer p \<longrightarrow> \<not> comprehensor p"
  shows "wayfarer christ \<and> \<not> pureWayfarer christ"
  using assms by blast

lemma identifying_christs_person_as_the_one_promised_in_deuteronomy_gives_him_the_title_prophet:
  fixes promised christ :: "'p"
    and raisedFromBrothers prophet appliesSaying :: "'p \<Rightarrow> bool"
  assumes "raisedFromBrothers promised \<and> prophet promised"
    "promised = christ"
    "appliesSaying christ"
  shows "raisedFromBrothers christ \<and> prophet christ \<and> appliesSaying christ"
  using assms by blast

end
