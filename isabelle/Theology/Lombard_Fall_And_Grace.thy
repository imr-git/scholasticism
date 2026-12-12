theory Lombard_Fall_And_Grace
  imports Lombard_Creation_And_Image
begin

lemma innocent_birth_does_not_require_adult_stature:
  fixes child :: "'person"
    and innocent bornSmall adult :: "'person \<Rightarrow> bool"
  assumes withoutSin: "innocent child"
    and maternalBirth: "bornSmall child"
    and stature: "\<forall>p. bornSmall p \<longrightarrow> \<not> adult p"
  shows "\<not> (\<forall>p. innocent p \<longrightarrow> adult p)"
  using assms by metis

lemma transmitted_command_binds_the_second_recipient:
  fixes adam eve :: "'person"
    and addressed bound :: "'person \<Rightarrow> bool"
    and communicates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes original: "addressed adam"
    and transmission: "communicates adam eve"
    and norm: "\<forall>p q. addressed p \<longrightarrow> communicates p q \<longrightarrow> bound q"
    and distinct: "eve \<noteq> adam"
  shows "bound eve \<and> \<not> (\<forall>p. bound p \<longrightarrow> p = adam)"
  using assms by metis

lemma self_incurred_ignorance_does_not_excuse_as_such:
  fixes subject :: "'agent"
    and deceived culpableSource excused :: "'agent \<Rightarrow> bool"
  assumes error: "deceived subject"
    and pride: "culpableSource subject"
    and responsibility: "\<forall>p. culpableSource p \<longrightarrow> \<not> excused p"
  shows "\<not> (\<forall>p. deceived p \<longrightarrow> excused p)"
  using assms by metis

lemma knowledge_sufficient_for_obedience_is_not_prescience:
  fixes adam :: "'agent"
    and knowsPrecept knowsMaker foreseesOwnFall :: "'agent \<Rightarrow> bool"
  assumes command: "knowsPrecept adam"
    and maker: "knowsMaker adam"
    and future: "\<not> foreseesOwnFall adam"
  shows "\<not> (\<forall>p. knowsPrecept p \<longrightarrow> knowsMaker p \<longrightarrow> foreseesOwnFall p)"
  using assms by metis

lemma full_consent_can_precede_external_execution:
  fixes act :: "'act"
    and consents opportunity performs :: "'act \<Rightarrow> bool"
  assumes intention: "consents act"
    and obstacle: "\<not> opportunity act"
    and necessity: "\<forall>a. performs a \<longrightarrow> opportunity a"
  shows "\<exists>a. consents a \<and> \<not> performs a"
  using assms by metis

lemma two_offices_of_reason_can_differ_in_consent:
  fixes thought :: "'act"
    and delight decision :: "'act \<Rightarrow> bool"
  assumes lower: "delight thought"
    and noElection: "\<not> decision thought"
  shows "\<not> (\<forall>a. delight a \<longrightarrow> decision a)"
  using assms by metis

lemma freedom_from_coercion_persists_under_bondage:
  fixes fallen :: "'agent"
    and voluntary uncoerced boundBySin freeOfSin :: "'agent \<Rightarrow> bool"
  assumes choice: "voluntary fallen"
    and nature: "\<forall>p. voluntary p \<longrightarrow> uncoerced p"
    and bondage: "boundBySin fallen"
    and incompatibility: "\<forall>p. boundBySin p \<longrightarrow> \<not> freeOfSin p"
  shows "\<exists>p. uncoerced p \<and> \<not> freeOfSin p"
  using assms by metis

lemma prevenience_and_subsequence_do_not_form_a_circle:
  fixes firstGift goodWill laterGift :: "'stage"
    and prior :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes prevenient: "prior firstGift goodWill"
    and subsequent: "prior goodWill laterGift"
    and transitive: "\<forall>x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
    and strict: "\<forall>x. \<not> prior x x"
  shows "firstGift \<noteq> laterGift"
  using assms by metis

lemma free_choice_fails_the_no_misuse_criterion:
  fixes choice :: "'good"
    and highest canMisuse :: "'good \<Rightarrow> bool"
  assumes abuse: "canMisuse choice"
    and criterion: "\<forall>g. highest g \<longrightarrow> \<not> canMisuse g"
  shows "\<not> highest choice"
  using assms by metis

lemma first_virtue_is_not_earned_by_its_own_first_exercise:
  fixes gift exercise :: "'ground"
    and prior :: "'ground \<Rightarrow> 'ground \<Rightarrow> bool"
    and earnedByExercise :: "bool"
  assumes capacity: "prior gift exercise"
    and merit: "earnedByExercise \<longrightarrow> prior exercise gift"
    and asymmetric: "\<forall>x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "\<not> earnedByExercise"
  using assms by metis

lemma meritorious_act_requires_consent_and_aid:
  fixes merits consents helped :: "'agent \<Rightarrow> bool"
  assumes voluntary: "\<forall>p. merits p \<longrightarrow> consents p"
    and grace: "\<forall>p. merits p \<longrightarrow> helped p"
  shows "(\<forall>p. merits p \<longrightarrow> consents p \<and> helped p) \<and> \<not> (\<exists>p. merits p \<and> \<not> helped p)"
  using assms by metis

lemma loss_at_the_fall_does_not_exclude_prior_virtue:
  fixes before fall :: "'stage"
    and virtuous :: "'stage \<Rightarrow> bool"
  assumes original: "virtuous before"
    and violation: "\<not> virtuous fall"
  shows "before \<noteq> fall \<and> \<not> (\<forall>s. \<not> virtuous s)"
  using assms by metis

end
