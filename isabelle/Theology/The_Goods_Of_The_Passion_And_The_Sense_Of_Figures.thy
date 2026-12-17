theory The_Goods_Of_The_Passion_And_The_Sense_Of_Figures
  imports Necessity_Under_An_End_And_Freedom_To_Choose_Means
begin

lemma a_simpler_means_would_prevail_if_the_comparison_were_exhausted_by_one_result:
  fixes bare passion :: "'m"
    and simpler preferred :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and frees :: "'m \<Rightarrow> bool"
  assumes "frees bare \<and> frees passion"
    "\<forall> x y. frees x \<longrightarrow> frees y \<longrightarrow> simpler x y \<longrightarrow> preferred x y"
    "simpler bare passion"
  shows "preferred bare passion"
  using assms by blast

lemma two_eyes_ordered_to_better_sight_refute_the_simple_exclusion_of_plural_means:
  fixes left right :: "'m"
    and vision :: "'e"
    and serves :: "'m \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "left \<noteq> right"
    "serves left vision"
    "serves right vision"
  shows "\<not> (\<forall> x y e. serves x e \<longrightarrow> serves y e \<longrightarrow> x = y)"
  using assms by blast

lemma ranking_a_natural_death_above_an_imposed_death_requires_a_ranking_by_naturalness:
  fixes naturalDeath passion :: "'d"
    and natural fromWithout :: "'d \<Rightarrow> bool"
    and fitter :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "natural naturalDeath \<and> fromWithout passion"
    "\<forall> x y. natural x \<longrightarrow> fromWithout y \<longrightarrow> fitter x y"
  shows "fitter naturalDeath passion"
  using assms by blast

lemma an_unwitnessed_death_would_leave_the_proclamation_without_public_evidence_for_a_necessary_antecedent:
  fixes privateDeath :: "'d"
    and hidden attestedDeath publiclyEvidencedResurrection :: "'d \<Rightarrow> bool"
  assumes "hidden privateDeath"
    "\<forall> d. hidden d \<longrightarrow> \<not> attestedDeath d"
    "\<forall> d. publiclyEvidencedResurrection d \<longrightarrow> attestedDeath d"
  shows "\<not> attestedDeath privateDeath \<and> \<not> publiclyEvidencedResurrection privateDeath"
  using assms by blast

lemma an_unjust_captors_lack_of_title_removes_one_proposed_reason_for_payment:
  fixes captivity :: "'c"
    and obtainedByFraud justTitle owedToCaptor :: "'c \<Rightarrow> bool"
  assumes "obtainedByFraud captivity"
    "\<forall> c. obtainedByFraud c \<longrightarrow> \<not> justTitle c"
    "\<forall> c. owedToCaptor c \<longrightarrow> justTitle c"
  shows "\<not> justTitle captivity \<and> \<not> owedToCaptor captivity"
  using assms by blast

lemma divine_permission_and_the_absence_of_a_captors_title_allow_satisfaction_without_payment_owed_to_the_captor:
  fixes captivity :: "'c"
    and deserved permitted wrongsCaptive justTitle owedToCaptor :: "'c \<Rightarrow> bool"
  assumes "deserved captivity"
    "\<forall> c. deserved c \<longrightarrow> permitted c"
    "wrongsCaptive captivity"
    "\<forall> c. justTitle c \<longrightarrow> \<not> wrongsCaptive c"
    "\<forall> c. owedToCaptor c \<longrightarrow> justTitle c"
  shows "permitted captivity \<and> \<not> justTitle captivity \<and> \<not> owedToCaptor captivity"
proof -
  have master: "(permitted captivity \<and> \<not> justTitle captivity) \<and> \<not> (\<forall> c. permitted c \<longrightarrow> justTitle c)" by (rule just_permission_of_a_captivity_does_not_give_the_captor_a_just_claim[where captivity=captivity and deserved=deserved and permitted=permitted and wrongsCaptive=wrongsCaptive and justTitle=justTitle, OF assms(1-4)])
  with assms(5) show ?thesis by blast
qed

lemma a_possible_alternative_to_the_chosen_way_does_not_contradict_augustines_denial_of_a_better_way:
  fixes passion alternative :: "'m"
    and possible better :: "'m \<Rightarrow> bool"
  assumes "possible alternative"
    "alternative \<noteq> passion"
    "\<forall> m. possible m \<longrightarrow> \<not> better m"
  shows "(\<exists> m. possible m \<and> m \<noteq> passion \<and> \<not> better m) \<and> \<not> (\<forall> m. possible m \<longrightarrow> m = passion)"
  using assms by blast

lemma strict_inclusion_of_the_goods_secured_gives_a_reason_to_prefer_one_sufficient_means:
  fixes passion bare :: "'m"
    and extra :: "'g"
    and brings :: "'m \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<forall> g. brings bare g \<longrightarrow> brings passion g"
    "brings passion extra"
    "\<not> brings bare extra"
  shows "(\<forall> g. brings bare g \<longrightarrow> brings passion g) \<and> \<not> (\<forall> g. brings passion g \<longrightarrow> brings bare g)"
  using assms by blast

lemma requiring_the_antitype_to_repeat_every_feature_would_extend_a_sacrificial_instance_to_the_cross:
  fixes mode :: "'f"
    and inFigure inFulfillment :: "'f \<Rightarrow> bool"
  assumes "inFigure mode"
    "\<not> inFulfillment mode"
  shows "\<not> (\<forall> f. inFigure f \<longrightarrow> inFulfillment f)"
  using assms by blast

lemma correspondence_in_the_wood_of_the_altar_can_coexist_with_difference_in_the_fire:
  fixes wood materialFire :: "'f"
    and altar cross :: "'f \<Rightarrow> bool"
  assumes "altar wood \<and> altar materialFire"
    "cross wood \<and> \<not> cross materialFire"
  shows "(\<exists> f. altar f \<and> cross f) \<and> \<not> (\<forall> f. altar f \<longrightarrow> cross f)"
  using assms by blast

lemma the_objection_from_disgrace_depends_on_taking_all_external_shame_as_a_disqualifying_defect:
  fixes cross :: "'e"
    and outwardShame disqualifying assumed :: "'e \<Rightarrow> bool"
  assumes "outwardShame cross"
    "\<forall> e. outwardShame e \<longrightarrow> disqualifying e"
    "\<forall> e. disqualifying e \<longrightarrow> \<not> assumed e"
  shows "\<not> assumed cross"
  using assms by blast

lemma externally_inflicted_dishonor_need_not_diminish_the_virtue_of_its_recipient:
  fixes christ :: "'p"
    and bearsShame inwardDefect completeVirtue :: "'p \<Rightarrow> bool"
  assumes "bearsShame christ"
    "completeVirtue christ"
    "\<forall> p. completeVirtue p \<longrightarrow> \<not> inwardDefect p"
  shows "(bearsShame christ \<and> \<not> inwardDefect christ) \<and> \<not> (\<forall> p. bearsShame p \<longrightarrow> inwardDefect p)"
  using assms by blast

lemma joining_the_blessing_and_curse_texts_as_exclusive_personal_predicates_produces_the_objects_difficulty:
  fixes christ :: "'p"
    and blessed cursedUponTree onTree :: "'p \<Rightarrow> bool"
  assumes "blessed christ"
    "\<forall> p. onTree p \<longrightarrow> cursedUponTree p"
    "\<forall> p. blessed p \<longrightarrow> \<not> cursedUponTree p"
  shows "\<not> onTree christ"
  using assms by blast

lemma bearing_the_penal_consequence_named_by_the_curse_does_not_entail_personal_fault:
  fixes christ :: "'p"
    and mortal bearsConsequence personallyGuilty :: "'p \<Rightarrow> bool"
  assumes "mortal christ"
    "\<forall> p. mortal p \<longrightarrow> bearsConsequence p"
    "\<not> personallyGuilty christ"
  shows "(bearsConsequence christ \<and> \<not> personallyGuilty christ) \<and> \<not> (\<forall> p. bearsConsequence p \<longrightarrow> personallyGuilty p)"
  using assms by blast

lemma the_qualified_death_named_in_philippians_belongs_to_the_obedience_it_describes:
  fixes passion :: "'e"
    and obedientToDeath deathOnCross :: "'e \<Rightarrow> bool"
  assumes "obedientToDeath passion \<and> deathOnCross passion"
  shows "\<exists> e. deathOnCross e \<and> obedientToDeath e"
  using assms by blast

lemma an_image_joining_two_peoples_does_not_require_the_peoples_to_be_identical:
  fixes former gentiles :: "'p"
    and christ :: "'c"
    and gathers :: "'c \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "former \<noteq> gentiles"
    "gathers christ former"
    "gathers christ gentiles"
  shows "(\<exists> c. gathers c former \<and> gathers c gentiles) \<and> \<not> (\<forall> a b. gathers christ a \<longrightarrow> gathers christ b \<longrightarrow> a = b)"
  using assms by blast

end
