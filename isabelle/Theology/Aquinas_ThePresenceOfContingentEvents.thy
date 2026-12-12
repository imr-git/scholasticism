theory Aquinas_ThePresenceOfContingentEvents
  imports Aquinas_IndividualsAndUnboundedObjectsOfKnowledge
begin

lemma the_first_objection_requires_necessity_to_pass_from_the_first_cause_to_every_effect:
  fixes first event :: "'kind"
    and necessary contingent :: "'kind \<Rightarrow> bool"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "necessary first \<and> causes first event"
    "\<forall> x y. necessary x \<longrightarrow> causes x y \<longrightarrow> necessary y"
    "\<forall> x. necessary x \<longrightarrow> \<not> contingent x"
  shows "\<not> contingent event"
  using assms by auto

lemma modal_closure_is_valid_when_the_known_antecedent_and_the_consequent_keep_one_scope:
  fixes eligible foreknown occurs :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. eligible w \<longrightarrow> foreknown w"
    "\<forall> w. eligible w \<longrightarrow> foreknown w \<longrightarrow> occurs w"
  shows "\<forall> w. eligible w \<longrightarrow> occurs w"
  using assms by auto

lemma a_requirement_of_absolute_necessity_for_every_known_object_excludes_contingents_by_definition:
  fixes event :: "'kind"
    and divinelyKnown necessaryInItself futureContingent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. divinelyKnown x \<longrightarrow> necessaryInItself x"
    "\<forall> x. futureContingent x \<longrightarrow> \<not> necessaryInItself x"
    "futureContingent event"
  shows "\<not> divinelyKnown event"
  using assms by auto

lemma the_psalms_universal_scope_reaches_a_freely_chosen_human_deed:
  fixes chosenDeed :: "'kind"
    and humanDeed contingent known :: "'kind \<Rightarrow> bool"
  assumes "humanDeed chosenDeed \<and> contingent chosenDeed"
    "\<forall> x. humanDeed x \<longrightarrow> known x"
  shows "\<exists> x. humanDeed x \<and> contingent x \<and> known x"
  using assms by auto

lemma socrates_can_be_known_as_seated_in_the_present_while_his_sitting_has_a_contingent_cause:
  fixes sitting :: "'person"
    and moment :: "'kind"
    and actualAt eternallyPresent knownAsPresent :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and contingentInCause :: "'person \<Rightarrow> bool"
  assumes "\<forall> x t. actualAt x t \<longrightarrow> eternallyPresent x t"
    "\<forall> x t. eternallyPresent x t \<longrightarrow> knownAsPresent x t"
    "actualAt sitting moment"
    "contingentInCause sitting"
  shows "actualAt sitting moment \<and> contingentInCause sitting \<and> knownAsPresent sitting moment"
  using future_contingent_known_in_its_presence[where actualAt=actualAt and eternallyPresent=eternallyPresent and knownAsPresent=knownAsPresent and contingentInCause=contingentInCause, OF assms(1,2), rule_format, of sitting moment] assms(3,4) by blast

lemma indistinguishable_causal_antecedents_with_different_outcomes_cannot_determine_one_prediction:
  fixes sitting standing :: "'person"
    and dataAt :: "'person \<Rightarrow> 'kind"
    and seated :: "'person \<Rightarrow> bool"
    and predict :: "'kind \<Rightarrow> bool"
  assumes "dataAt sitting = dataAt standing"
    "seated sitting \<and> \<not> seated standing"
  shows "\<not> (\<forall> w. predict (dataAt w) \<longleftrightarrow> seated w)"
  using assms(1,2) by metis

lemma unfailing_sunlight_does_not_make_a_seed_germinate_in_every_proximate_condition:
  fixes favorable unsuitable :: "'kind"
    and sun localReady germinates :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. sun w"
    "localReady favorable \<and> \<not> localReady unsuitable"
    "\<forall> w. germinates w \<longleftrightarrow> sun w \<and> localReady w"
  shows "germinates favorable \<and> \<not> germinates unsuitable \<and> \<not> (\<forall> w. sun w \<longrightarrow> germinates w)"
  using assms(1)[rule_format, of favorable] assms(1)[rule_format, of unsuitable] assms(2) assms(3)[rule_format, of favorable] assms(3)[rule_format, of unsuitable] by blast

lemma a_past_orientation_to_a_future_event_may_be_fixed_even_if_the_event_fails:
  fixes beforeEvent afterEvent :: "'kind"
    and hadAnticipated nowOccurs :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. hadAnticipated w"
    "\<not> nowOccurs afterEvent"
  shows "hadAnticipated beforeEvent \<and> hadAnticipated afterEvent \<and> \<not> nowOccurs afterEvent"
  using assms by auto

lemma a_true_report_can_embed_a_false_assertion_without_inheriting_its_truth_value:
  fixes falseClaim :: "'kind"
    and uttered trueContent trueReport :: "'kind \<Rightarrow> bool"
  assumes "uttered falseClaim \<and> \<not> trueContent falseClaim"
    "\<forall> p. trueReport p \<longleftrightarrow> uttered p"
  shows "trueReport falseClaim \<and> \<not> (\<forall> p. trueReport p \<longrightarrow> trueContent p)"
  using assms by auto

lemma the_unfailing_remote_cause_alone_cannot_supply_the_conditional_about_the_plant:
  fixes favorable unsuitable :: "'kind"
    and sun localReady germinates :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. sun w"
    "localReady favorable \<and> \<not> localReady unsuitable"
    "\<forall> w. germinates w \<longleftrightarrow> sun w \<and> localReady w"
  shows "\<not> (\<forall> w. sun w \<longrightarrow> germinates w)"
  using unfailing_sunlight_does_not_make_a_seed_germinate_in_every_proximate_condition[where favorable=favorable and unsuitable=unsuitable and sun=sun and localReady=localReady and germinates=germinates, OF assms] by blast

lemma necessity_under_the_present_divine_view_and_necessity_over_proximate_alternatives_have_distinct_domains:
  fixes actual other :: "'kind"
    and preservingPresent proximalAlternative occurs :: "'kind \<Rightarrow> bool"
  assumes "preservingPresent actual"
    "\<forall> w. preservingPresent w \<longrightarrow> occurs w"
    "proximalAlternative other \<and> \<not> occurs other"
  shows "occurs actual \<and> (\<forall> w. preservingPresent w \<longrightarrow> occurs w) \<and> \<not> (\<forall> w. proximalAlternative w \<longrightarrow> occurs w)"
  using assms by auto

lemma the_travelers_view_can_omit_a_later_walker_while_the_elevated_view_includes_both:
  fixes first follower :: "'kind"
    and onRoad seenFromAbove seenByTraveler :: "'kind \<Rightarrow> bool"
  assumes "onRoad first \<and> onRoad follower"
    "\<forall> x. onRoad x \<longrightarrow> seenFromAbove x"
    "\<not> seenByTraveler follower"
  shows "(seenFromAbove first \<and> seenFromAbove follower) \<and> \<not> (\<forall> x. seenFromAbove x \<longrightarrow> seenByTraveler x)"
  using assms by auto

lemma the_necessity_of_factivity_does_not_make_an_act_necessary_in_all_its_own_causal_alternatives:
  fixes actual :: "'kind"
    and known occurs :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. known w \<longrightarrow> occurs w"
    "known actual"
    "\<exists> w. \<not> occurs w"
  shows "occurs actual \<and> (\<exists> w. \<not> occurs w \<and> \<not> known w) \<and> \<not> (\<forall> w. occurs w)"
  using foreknowledge_is_infallible_in_each_circumstance[where actual=actual and foreknown=known and occurs=occurs, OF assms] assms(3) by blast

lemma a_temporally_unvarying_knowledge_relation_need_not_be_an_intrinsic_quality_of_the_object:
  fixes stone :: "'kind"
    and continuouslyKnown materialInItself materiallyInIntellect :: "'kind \<Rightarrow> bool"
  assumes "continuouslyKnown stone \<and> materialInItself stone \<and> \<not> materiallyInIntellect stone"
  shows "\<not> (\<forall> x. continuouslyKnown x \<longrightarrow> materialInItself x \<longrightarrow> materiallyInIntellect x)"
  using assms by auto

end
