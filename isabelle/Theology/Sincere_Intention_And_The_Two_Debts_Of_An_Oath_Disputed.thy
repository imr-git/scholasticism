theory Sincere_Intention_And_The_Two_Debts_Of_An_Oath_Disputed
  imports Religious_Honor_And_The_Use_Of_Visible_Signs_Disputed
begin

lemma an_unfulfilled_plan_to_visit_corinth_is_compatible_with_pauls_sincerity_in_announcing_it:
  fixes sincerelyAnnounced cameToPass :: "'a \<Rightarrow> bool"
    and visit :: "'a"
  assumes "sincerelyAnnounced visit"
    "\<not> cameToPass visit"
  shows "\<not> (\<forall> a. sincerelyAnnounced a \<longrightarrow> cameToPass a)"
  using assms by blast

lemma a_sworn_intention_to_do_wrong_refutes_the_claim_that_every_oath_binds_to_performance:
  fixes sworn justContent bindsToPerform :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "sworn act"
    "\<not> justContent act"
    "\<forall> a. bindsToPerform a \<longrightarrow> justContent a"
  shows "\<not> (\<forall> a. sworn a \<longrightarrow> bindsToPerform a)"
  using assms by blast

lemma historical_releases_from_oaths_under_duress_supply_counterexamples_to_perpetual_obligation:
  fixes historicallySworn released stillObligatory :: "'a \<Rightarrow> bool"
    and coercedPromise :: "'a"
  assumes "historicallySworn coercedPromise"
    "released coercedPromise"
    "\<forall> a. released a \<longrightarrow> \<not> stillObligatory a"
  shows "\<not> (\<forall> a. historicallySworn a \<longrightarrow> stillObligatory a)"
  using assms by blast

lemma opposed_intentions_cannot_both_define_binding_performance_under_a_single_undivided_obligation:
  fixes binding :: "'a \<Rightarrow> bool"
    and incompatible :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and speakersObject hearersObject :: "'a"
  assumes "incompatible speakersObject hearersObject"
    "\<forall> a b. incompatible a b \<longrightarrow> binding a \<longrightarrow> \<not> binding b"
  shows "\<not> (binding speakersObject \<and> binding hearersObject)"
  using assms by blast

lemma matthews_injunction_to_render_supposes_a_real_debt_in_at_least_the_oath_that_is_duly_rendered:
  fixes owedUnderPrecept requiresPerformance :: "'a \<Rightarrow> bool"
    and properPromise :: "'a"
  assumes "owedUnderPrecept properPromise"
    "\<forall> a. owedUnderPrecept a \<longrightarrow> requiresPerformance a"
  shows "\<exists> a. requiresPerformance a"
  using assms by blast

lemma truthful_announcement_of_a_plan_and_the_duty_to_make_a_sworn_undertaking_true_differ_in_time:
  fixes plans saysHePlans swearsProperly owesPerformance :: "'a \<Rightarrow> bool"
    and project :: "'a"
  assumes "plans project"
    "saysHePlans project"
    "swearsProperly project"
    "\<forall> a. swearsProperly a \<longrightarrow> owesPerformance a"
  shows "(saysHePlans project \<and> plans project) \<and> owesPerformance project"
  using assms by blast

lemma an_indeterminate_request_later_found_wrong_cannot_become_obligatory_by_a_prior_sworn_promise:
  fixes bindsToPerform withinPower justContent :: "'a \<Rightarrow> bool"
    and laterDemand :: "'a"
  assumes "\<forall> a. bindsToPerform a \<longrightarrow> withinPower a"
    "\<forall> a. bindsToPerform a \<longrightarrow> justContent a"
    "\<not> justContent laterDemand"
  shows "\<not> bindsToPerform laterDemand"
  by (rule a_promissory_oath_concerns_what_the_speaker_can_rightly_perform[where withinPower=withinPower and justContent=justContent]) (use assms in auto)+

lemma removal_of_the_extorters_claim_and_a_duty_of_conscience_are_distinguished_by_their_recipients:
  fixes owesUnderOath :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and undertaking :: "'a"
    and coercer god :: "'p"
  assumes "\<not> owesUnderOath undertaking coercer"
    "owesUnderOath undertaking god"
  shows "coercer \<noteq> god \<and> \<not> (\<forall> p. owesUnderOath undertaking p)"
  using assms by auto

definition governing_sense :: "bool \<Rightarrow> 'i \<Rightarrow> 'i \<Rightarrow> 'i" where
  "governing_sense deceit speaker hearer = (if deceit then hearer else speaker)"

lemma the_reasonable_sense_of_the_hearer_and_the_intent_of_the_speaker_govern_different_cases:
  assumes "speaker \<noteq> hearer"
  shows "governing_sense False speaker hearer = speaker \<and>
    governing_sense True speaker hearer = hearer \<and>
    governing_sense False speaker hearer \<noteq> governing_sense True speaker hearer"
  using assms by (simp add: governing_sense_def)

lemma an_oath_adds_an_appeal_to_a_witness_but_the_number_of_features_is_not_a_comparison_of_obligations:
  fixes addsWitnessTo strongerThan :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and oath promise :: "'a"
  assumes "addsWitnessTo oath promise"
    "\<forall> a b. addsWitnessTo a b \<longrightarrow> strongerThan a b"
  shows "strongerThan oath promise"
  using assms by blast

lemma strengthening_a_vow_by_an_oath_implies_superiority_only_if_confirmation_is_always_by_something_stronger:
  fixes confirms stronger :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and oath vow :: "'a"
  assumes "confirms oath vow"
    "\<forall> a b. confirms a b \<longrightarrow> stronger a b"
  shows "stronger oath vow"
  using assms by blast

lemma the_comparison_between_divine_truth_and_human_deliberation_needs_an_exhaustive_account_of_the_sources_of_each_debt:
  fixes ground :: "'a \<Rightarrow> 'g"
    and higherGround :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and stronger :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and vow oath :: "'a"
    and deliberation divineTruth :: "'g"
  assumes "ground vow = deliberation"
    "ground oath = divineTruth"
    "higherGround divineTruth deliberation"
    "\<forall> a b. higherGround (ground a) (ground b) \<longrightarrow> stronger a b"
  shows "stronger oath vow"
  using assms by metis

lemma the_contrary_compares_the_creditors_of_a_vow_and_a_promise_given_under_oath_to_another_person:
  fixes givenTo :: "'a \<Rightarrow> 'p"
    and prior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and greaterDebt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and vow swornPromise :: "'a"
    and god person :: "'p"
  assumes "givenTo vow = god"
    "givenTo swornPromise = person"
    "prior god person"
    "\<forall> a b. prior (givenTo a) (givenTo b) \<longrightarrow> greaterDebt a b"
  shows "greaterDebt vow swornPromise"
  using assms by metis

lemma lombards_definition_places_a_proper_vow_among_promises_whose_recipient_is_god:
  fixes v :: "'u"
    and attests :: "'u \<Rightarrow> 'p \<Rightarrow> bool"
    and voluntary toGod concerningGod :: "'p \<Rightarrow> bool"
  assumes "IsProperVow attests voluntary toGod concerningGod v"
  shows "\<not> (\<forall> p. attests v p \<longrightarrow> \<not> toGod p)"
  using a_proper_vow_attests_a_voluntary_promise_to_god_concerning_the_things_of_god[where attests=attests and voluntary=voluntary and toGod=toGod and concerningGod=concerningGod and v=v, OF assms(1)] by (rule conjunct2)

lemma two_grounds_of_assurance_can_coincide_without_one_of_them_outranking_the_other:
  fixes supports :: "'g \<Rightarrow> bool"
    and outranks :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and promise witness :: "'g"
  assumes "supports promise"
    "supports witness"
    "\<not> outranks witness promise"
  shows "(supports promise \<and> supports witness) \<and> \<not> outranks witness promise"
  using assms by blast

lemma deliberation_belongs_to_the_person_vowing_while_the_divine_recipient_supplies_a_distinct_ground_of_fidelity:
  fixes groundsVow deliberationOfAgent :: "'g \<Rightarrow> bool"
    and divineFidelity :: "'g"
  assumes "groundsVow divineFidelity"
    "\<not> deliberationOfAgent divineFidelity"
  shows "\<not> (\<forall> g. groundsVow g \<longrightarrow> deliberationOfAgent g)"
  using assms by blast

end
