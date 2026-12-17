theory Aquinas_DisclosedMysteriesAndTheLimitsOfTheAngelicCommission
  imports Aquinas_SignsOfThoughtAndTheUseOfAnIntellectualHabit Predestination_Assent_And_The_Angelic_Messenger Lombard_Faith_In_The_Mediator_And_Hope_Arguments
begin

lemma knowing_the_highest_mystery_does_not_by_rank_alone_entail_knowing_every_lesser_particular:
  fixes incarnation circumstance :: "'kind"
    and revealed known mystery :: "'kind \<Rightarrow> bool"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "revealed incarnation \<and> mystery incarnation"
    "\<forall> m. revealed m \<longrightarrow> known m"
    "rank circumstance < rank incarnation"
    "mystery circumstance \<and> \<not> known circumstance"
  shows "(\<exists> m. mystery m \<and> known m) \<and> \<not> (\<forall> x y. known x \<longrightarrow> rank y < rank x \<longrightarrow> known y)"
  using assms by blast

lemma augustines_distinction_between_a_mystery_disclosed_in_god_and_its_later_execution_avoids_dating_both_forms_of_knowledge_to_the_same_stage:
  fixes first later :: "'kind"
    and knownInPlan publiclyEnacted recognizedInEvent :: "'kind \<Rightarrow> bool"
  assumes "knownInPlan first \<and> \<not> publiclyEnacted first"
    "publiclyEnacted later \<and> recognizedInEvent later"
    "\<forall> t. recognizedInEvent t \<longrightarrow> publiclyEnacted t"
  shows "(knownInPlan first \<and> \<not> recognizedInEvent first) \<and> recognizedInEvent later \<and> first \<noteq> later"
  using assms by metis

lemma the_inclusion_of_every_mystery_in_divine_wisdom_implies_the_viewers_knowledge_only_if_vision_transfers_to_every_content:
  fixes mystery inWisdom known :: "'kind \<Rightarrow> bool"
    and seesWisdom :: "bool"
  assumes "seesWisdom"
    "\<forall> m. mystery m \<longrightarrow> inWisdom m"
  shows "((\<forall> m. seesWisdom \<longrightarrow> inWisdom m \<longrightarrow> known m) \<longrightarrow> (\<forall> m. mystery m \<longrightarrow> known m)) \<and> ((\<exists> m. mystery m \<and> \<not> known m) \<longrightarrow> \<not> (\<forall> m. seesWisdom \<longrightarrow> inWisdom m \<longrightarrow> known m))"
  using assms by blast

lemma a_mystery_taught_through_an_angel_is_known_to_its_teacher_without_every_divine_design_having_to_be_taught:
  fixes delivered other :: "'kind"
    and prophetReceives angelTeaches angelKnows :: "'kind \<Rightarrow> bool"
  assumes "prophetReceives delivered"
    "\<forall> p. prophetReceives p \<longrightarrow> angelTeaches p"
    "\<forall> p. angelTeaches p \<longrightarrow> angelKnows p"
    "\<not> angelTeaches other"
  shows "angelKnows delivered \<and> delivered \<noteq> other \<and> \<not> (\<forall> p. prophetReceives p)"
  using assms by metis

lemma a_learner_in_dionysiuss_reading_of_isaiah_refutes_universal_prior_knowledge_of_gracious_acts:
  fixes learner :: "'person"
    and detail general :: "'kind"
    and knownBefore taughtNow knowsAfter :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "taughtNow learner detail"
    "\<forall> a m. taughtNow a m \<longrightarrow> \<not> knownBefore a m \<and> knowsAfter a m"
    "knownBefore learner general"
  shows "(\<not> knownBefore learner detail \<and> knowsAfter learner detail) \<and> detail \<noteq> general \<and> \<not> (\<forall> a m. knownBefore a m)"
  using assms by metis

lemma an_unrevealed_choice_of_a_rational_creature_and_a_disclosed_free_divine_purpose_have_different_grounds_of_access:
  fixes angel :: "'person"
    and thought mystery :: "'kind"
    and readNaturally signs direct :: "'kind \<Rightarrow> bool"
    and natural disclosed graced :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. readNaturally x \<longrightarrow> signs x \<or> direct x"
    "\<forall> x. \<not> direct x"
    "\<not> signs thought"
    "\<not> natural angel mystery"
    "disclosed angel mystery"
    "\<forall> a x. disclosed a x \<longrightarrow> graced a x"
  shows "\<not> readNaturally thought \<and> graced angel mystery \<and> \<not> natural angel mystery"
  using signs_of_thought_and_unmanifested_free_thought[where readsNaturally=readNaturally and signOf=signs and knowsWillDirectly=direct] graced_disclosure_of_hidden_mysteries[where angel=angel and mystery=mystery and naturallyKnown=natural and disclosed=disclosed and knownByGrace=graced] assms by blast

lemma a_superior_can_pass_one_divine_teaching_to_another_intelligence_without_passing_everything_it_knows:
  fixes higher lower :: "'person"
    and teaching other :: "'kind"
    and distinguishes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and adapted receives :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and understands :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "distinguishes higher teaching"
    "\<forall> f. distinguishes higher f \<longrightarrow> adapted f lower"
    "receives teaching lower"
    "\<forall> f x. adapted f x \<longrightarrow> receives f x \<longrightarrow> understands x f"
    "understands higher other \<and> \<not> understands lower other"
  shows "understands lower teaching \<and> teaching \<noteq> other \<and> \<not> (\<forall> m. understands higher m \<longrightarrow> understands lower m)"
  using illumination_adapts_a_universal_truth_to_a_lesser_recipient[where higher=higher and lower=lower and teaching=teaching and distinguishes=distinguishes and adaptedTo=adapted and receives=receives and canUnderstand=understands] assms by blast

lemma an_angel_can_be_commissioned_to_announce_the_incarnation_without_knowing_every_particular_of_its_manner:
  fixes event manner :: "'kind"
    and divine disclosed known announce :: "'kind \<Rightarrow> bool"
  assumes "disclosed event"
    "\<not> disclosed manner"
    "divine manner"
    "\<forall> p. known p \<longleftrightarrow> disclosed p"
    "\<forall> p. known p \<longrightarrow> announce p"
  shows "(known event \<and> announce event) \<and> \<not> known manner \<and> event \<noteq> manner"
  using the_announcer_can_know_what_will_occur_while_still_asking_how_the_mystery_is_accomplished[where divine=divine and disclosed=disclosed and known=known and announce=announce and event=event and manner=manner] assms by metis

lemma corneliuss_uncertainty_about_fulfilment_and_the_angels_later_instruction_both_preserve_earlier_knowledge_of_the_general_mystery:
  fixes cornelius angel :: "'person"
    and accepts knowsFulfilled instructed knowsDetail :: "'person \<Rightarrow> bool"
  assumes "accepts cornelius"
    "\<not> knowsFulfilled cornelius"
    "\<forall> p. accepts p \<longrightarrow> \<not> knowsFulfilled p \<longrightarrow> instructed p"
    "accepts angel \<and> \<not> knowsDetail angel"
  shows "(instructed cornelius \<and> \<not> (\<forall> p. accepts p \<longrightarrow> knowsFulfilled p)) \<and> \<not> (\<forall> p. accepts p \<longrightarrow> knowsDetail p)"
  using cornelius_can_hold_the_incarnation_without_knowing_whether_it_is_already_past[where cornelius=cornelius and accepts=accepts and knowsFulfilled=knowsFulfilled and instructed=instructed] assms by blast

lemma a_vision_whose_finite_participation_precludes_comprehension_can_leave_a_possible_divine_effect_unseen:
  fixes angel :: "'person"
    and created comprehends unlimited :: "'person \<Rightarrow> bool"
    and possible :: "'kind \<Rightarrow> bool"
    and seen :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "created angel"
    "\<forall> x. created x \<longrightarrow> \<not> unlimited x"
    "\<forall> x. comprehends x \<longrightarrow> unlimited x"
    "\<forall> x. (\<forall> f. possible f \<longrightarrow> seen x f) \<longrightarrow> comprehends x"
  shows "\<not> comprehends angel \<and> (\<exists> f. possible f \<and> \<not> seen angel f)"
  using vision_falls_short_of_comprehension[where created=created and comprehends=comprehends and unlimitedLight=unlimited] all_possible_effects_would_comprehend_power[where created=created and comprehends=comprehends and possibleEffect=possible and seen=seen] assms by blast

lemma the_apostles_can_know_a_particular_of_the_same_salvation_that_the_earlier_prophets_announced_in_general:
  fixes common detail :: "'kind"
    and early late :: "'kind \<Rightarrow> bool"
  assumes "early common"
    "\<forall> p. early p \<longrightarrow> late p"
    "late detail \<and> \<not> early detail"
  shows "(early common \<and> late common) \<and> (\<forall> p. early p \<longrightarrow> late p) \<and> (\<exists> p. late p \<and> \<not> early p) \<and> common \<noteq> detail"
  using assms by metis

end
