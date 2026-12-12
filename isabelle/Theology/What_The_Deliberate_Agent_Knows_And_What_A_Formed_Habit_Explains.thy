theory What_The_Deliberate_Agent_Knows_And_What_A_Formed_Habit_Explains
  imports Lombard_Counting_Faults_And_Final_Impenitence_Arguments Lombard_Pride_And_Initial_Knowledge_Arguments The_Three_Grounds_For_Comparing_Malice_And_Passion
begin

lemma deception_about_the_promised_gain_can_coexist_with_knowledge_of_the_precept_and_does_not_excuse_ignorance_of_that_precept:
  fixes chooser :: "'p"
    and precept promise :: "'c"
    and knows misjudges excusedForIgnorance :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and prefersGain acceptsLoss :: "'p \<Rightarrow> bool"
  assumes "knows chooser precept"
    "misjudges chooser promise"
    "\<forall> p q. excusedForIgnorance p q \<longrightarrow> \<not> knows p q"
    "prefersGain chooser"
    "\<forall> p. prefersGain p \<longrightarrow> acceptsLoss p"
  shows "(misjudges chooser promise \<and> knows chooser precept \<and> \<not> excusedForIgnorance chooser precept) \<and> acceptsLoss chooser \<and> \<not> (\<forall> p. acceptsLoss p \<longrightarrow> \<not> knows p precept)"
proof -
  note h = a_known_precept_blocks_an_excuse_for_ignorance_of_that_precept[where eve=chooser and command=precept and promise=promise and knows=knows and misjudges=misjudges and excusedForIgnorance=excusedForIgnorance, OF assms(1-3)]
  from h assms(1,4,5) show ?thesis by blast
qed

lemma a_publicly_manifest_failure_need_not_yet_be_a_deliberate_refusal_to_learn_in_elihus_charge:
  fixes refusing willing :: "'p"
    and seenByOthers couldLearn rejectsGuidance seeksGuidance affectedIgnorance :: "'p \<Rightarrow> bool"
  assumes "seenByOthers refusing \<and> seenByOthers willing"
    "couldLearn refusing \<and> couldLearn willing"
    "rejectsGuidance refusing \<and> seeksGuidance willing"
    "\<forall> p. seeksGuidance p \<longrightarrow> \<not> rejectsGuidance p"
    "\<forall> p. affectedIgnorance p \<longleftrightarrow> couldLearn p \<and> rejectsGuidance p"
  shows "(seenByOthers refusing \<and> affectedIgnorance refusing) \<and> (seenByOthers willing \<and> \<not> affectedIgnorance willing) \<and> \<not> (\<forall> p. seenByOthers p \<longrightarrow> affectedIgnorance p)"
  using assms by blast

lemma a_finite_history_of_culpable_antecedents_contains_a_fault_without_an_earlier_culpable_antecedent:
  fixes starting :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and fault :: "'e \<Rightarrow> bool"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fault starting"
    "\<forall> a e. fault a \<longrightarrow> fault e \<longrightarrow> causes a e \<longrightarrow> rank a < rank e"
  shows "\<exists> e. fault e \<and> \<not> (\<exists> a. fault a \<and> causes a e)"
proof -
  have climb: "\<And>n e. rank e = n \<Longrightarrow> fault e \<Longrightarrow> \<exists>c. fault c \<and> \<not> (\<exists>a. fault a \<and> causes a c)"
  proof -
    fix n :: nat
    show "\<And>e. rank e = n \<Longrightarrow> fault e \<Longrightarrow> \<exists>c. fault c \<and> \<not> (\<exists>a. fault a \<and> causes a c)"
    proof (induction n rule: less_induct)
      case (less n)
      then show ?case using assms(2) by metis
    qed
  qed
  from climb assms(1) show ?thesis by blast
qed

lemma aristotles_learner_can_produce_a_grammatical_result_before_possessing_the_knowledge_that_accounts_for_the_grammarians_work:
  fixes prompted skilled :: "'e"
    and correct informed followsPrompt fromArt :: "'e \<Rightarrow> bool"
  assumes "followsPrompt prompted \<and> \<not> informed prompted"
    "\<forall> e. followsPrompt e \<longrightarrow> correct e"
    "correct skilled \<and> informed skilled"
    "\<forall> e. fromArt e \<longleftrightarrow> correct e \<and> informed e"
  shows "(correct prompted \<and> \<not> fromArt prompted) \<and> fromArt skilled \<and> \<not> (\<forall> e. correct e \<longrightarrow> fromArt e)"
  using assms by blast

lemma regret_for_the_earlier_pleasure_in_aristotle_is_stronger_than_regret_only_for_its_unwelcome_consequence:
  fixes reconsidering calculating :: "'p"
    and enjoyed regretsPleasure regretsCost nowApproves :: "'p \<Rightarrow> bool"
  assumes "enjoyed reconsidering \<and> regretsPleasure reconsidering"
    "enjoyed calculating \<and> regretsCost calculating \<and> nowApproves calculating"
    "\<forall> p. regretsPleasure p \<longrightarrow> \<not> nowApproves p"
  shows "(enjoyed reconsidering \<and> \<not> nowApproves reconsidering) \<and> (regretsCost calculating \<and> \<not> regretsPleasure calculating) \<and> reconsidering \<noteq> calculating \<and> \<not> (\<forall> p. regretsCost p \<longrightarrow> regretsPleasure p)"
  using assms by blast

lemma the_geometer_who_restores_a_recent_loss_of_learning_need_never_reach_total_forgetfulness:
  fixes earlier lapse restored :: "'t"
    and forgotten retained :: "'k"
    and remembers :: "'t \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "\<forall> k. remembers earlier k"
    "\<not> remembers lapse forgotten \<and> remembers lapse retained"
    "remembers restored forgotten \<and> remembers restored retained"
  shows "((\<exists> k. \<not> remembers lapse k) \<and> (\<exists> k. remembers lapse k)) \<and> (earlier \<noteq> lapse \<and> lapse \<noteq> restored \<and> forgotten \<noteq> retained) \<and> \<not> (\<forall> t. (\<exists> k. \<not> remembers t k) \<longrightarrow> (\<forall> k. \<not> remembers t k))"
  using assms by blast

lemma losing_a_restraint_from_hope_and_losing_a_restraint_from_fear_can_have_the_same_practical_effect_with_opposed_expectations_of_pardon:
  fixes despairing presuming :: "'p"
    and requests trusts persists repents expectsImpunity restrained :: "'p \<Rightarrow> bool"
  assumes "\<not> trusts despairing"
    "\<forall> p. repents p \<longrightarrow> requests p"
    "\<forall> p. requests p \<longrightarrow> trusts p"
    "expectsImpunity presuming \<and> persists presuming"
    "\<forall> p. expectsImpunity p \<longrightarrow> trusts p"
    "\<forall> p. persists p \<longrightarrow> \<not> repents p"
    "restrained despairing \<longrightarrow> trusts despairing"
    "restrained presuming \<longrightarrow> \<not> expectsImpunity presuming"
  shows "(\<not> restrained despairing \<and> \<not> trusts despairing \<and> \<not> repents despairing) \<and> (\<not> restrained presuming \<and> trusts presuming \<and> \<not> repents presuming) \<and> despairing \<noteq> presuming"
proof -
  note h = despair_and_presumptuous_persistence_can_both_block_repentance_for_opposed_reasons[where despairing=despairing and presuming=presuming and requestsMercy=requests and trustsPardon=trusts and plansToPersist=persists and repents=repents and expectsImpunity=expectsImpunity, OF assms(1-6)]
  from h assms(1,4,7,8) show ?thesis by blast
qed

lemma knowing_a_remedys_name_and_performing_the_material_action_do_not_suffice_for_the_physicians_manner_of_acting:
  fixes casual trained :: "'p"
    and knowsName applies qualifiedForCase actsFromArt :: "'p \<Rightarrow> bool"
  assumes "(knowsName casual \<and> applies casual \<and> \<not> qualifiedForCase casual) \<and> (knowsName trained \<and> applies trained \<and> qualifiedForCase trained)"
    "\<forall> p. actsFromArt p \<longleftrightarrow> applies p \<and> qualifiedForCase p"
  shows "(knowsName casual \<and> applies casual \<and> \<not> actsFromArt casual) \<and> actsFromArt trained \<and> \<not> (\<forall> p. knowsName p \<longrightarrow> applies p \<longrightarrow> actsFromArt p)"
  using assms by blast

lemma gregorys_peter_and_the_hearers_who_hate_the_teacher_differ_on_their_inward_attachment_despite_both_failing_to_follow:
  fixes peter opponents :: "'p"
    and fails retainsFaith hatesTeacher rejectsWhatHeKnows :: "'p \<Rightarrow> bool"
  assumes "fails peter \<and> retainsFaith peter"
    "fails opponents \<and> hatesTeacher opponents"
    "\<forall> p. retainsFaith p \<longrightarrow> \<not> hatesTeacher p"
    "\<forall> p. hatesTeacher p \<longrightarrow> rejectsWhatHeKnows p"
  shows "(fails peter \<and> \<not> hatesTeacher peter) \<and> (fails opponents \<and> rejectsWhatHeKnows opponents) \<and> peter \<noteq> opponents \<and> \<not> (\<forall> p. fails p \<longrightarrow> hatesTeacher p)"
  using assms by blast

lemma a_community_that_has_a_good_law_but_fails_to_apply_it_differs_from_one_whose_rules_are_corrupt_before_any_application:
  fixes inactive illRuled :: "'c"
    and soundRule appliesRule actsWell :: "'c \<Rightarrow> bool"
  assumes "soundRule inactive \<and> \<not> appliesRule inactive"
    "\<not> soundRule illRuled \<and> appliesRule illRuled"
    "\<forall> c. actsWell c \<longrightarrow> soundRule c \<and> appliesRule c"
  shows "(\<not> actsWell inactive \<and> \<not> actsWell illRuled) \<and> (soundRule inactive \<and> \<not> soundRule illRuled) \<and> inactive \<noteq> illRuled \<and> \<not> (\<forall> c. \<not> actsWell c \<longrightarrow> \<not> soundRule c)"
  using assms by blast

lemma a_fault_whose_earlier_culpable_cause_itself_began_in_passion_need_not_have_malice_as_its_first_principle:
  fixes impulse first later :: "'a"
    and fault :: "'a \<Rightarrow> bool"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and startsInPassion startsInMalice :: "'a \<Rightarrow> bool"
  assumes "causes impulse first \<and> causes first later"
    "\<not> fault impulse \<and> fault first \<and> fault later"
    "\<forall> a. fault a \<longrightarrow> \<not> causes a first"
    "startsInPassion later"
    "\<forall> e. startsInPassion e \<longrightarrow> \<not> startsInMalice e"
  shows "(\<exists> x y. fault x \<and> fault y \<and> causes x y) \<and> (fault later \<and> (\<exists> x. fault x \<and> causes x later) \<and> \<not> startsInMalice later) \<and> \<not> (\<forall> y. fault y \<longrightarrow> (\<exists> x. fault x \<and> causes x y) \<longrightarrow> startsInMalice y)"
proof -
  note chain = a_first_fault_with_a_cause_other_than_fault_and_a_subsequent_fault_with_a_faulty_cause_can_both_occur[where source=impulse and first=first and later=later and fault=fault and causes=causes, OF assms(1-3)]
  from chain assms(1,2,4,5) show ?thesis by blast
qed

end
