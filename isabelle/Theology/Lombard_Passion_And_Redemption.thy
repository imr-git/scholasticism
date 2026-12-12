theory Lombard_Passion_And_Redemption
  imports Lombard_Incarnation
begin

lemma commissioned_audience_does_not_include_its_divine_sender:
  fixes christ :: "'subject"
    and creatureInScope hearer :: "'subject \<Rightarrow> bool"
    and humanityMade :: "bool"
  assumes commission: "\<forall>p. creatureInScope p \<longrightarrow> hearer p"
    and divineSender: "\<not> hearer christ"
    and assumption: "humanityMade"
  shows "\<not> creatureInScope christ \<and> humanityMade"
  using assms by metis

lemma impeccability_is_considered_with_the_union_retained:
  fixes united divineSubject sins :: "'circumstance \<Rightarrow> bool"
  assumes person: "\<forall>w. united w \<longrightarrow> divineSubject w"
    and impeccable: "\<forall>w. divineSubject w \<longrightarrow> \<not> sins w"
  shows "\<not> (\<exists>w. united w \<and> sins w)"
  using assms by metis

lemma later_manifestation_need_not_be_new_acquisition:
  fixes wisdom :: "'perfection"
    and presentAtConception shownLater firstAcquiredLater :: "'perfection \<Rightarrow> bool"
  assumes fullness: "presentAtConception wisdom"
    and appearance: "shownLater wisdom"
    and newness: "\<forall>x. firstAcquiredLater x \<longrightarrow> \<not> presentAtConception x"
  shows "shownLater wisdom \<and> \<not> firstAcquiredLater wisdom"
  using assms by metis

lemma knowledge_of_creation_does_not_transfer_its_power:
  fixes creation :: "'work"
    and knowsHow canPerform :: "'work \<Rightarrow> bool"
  assumes understands: "knowsHow creation"
    and creaturelyLimit: "\<not> canPerform creation"
  shows "\<not> (\<forall>a. knowsHow a \<longrightarrow> canPerform a)"
  using assms by metis

lemma true_sorrow_need_not_overwhelm_reason:
  fixes sorrow :: "'affect"
    and realSorrow passionProper overcomesReason :: "'affect \<Rightarrow> bool"
  assumes garden: "realSorrow sorrow"
    and ordered: "\<not> overcomesReason sorrow"
    and domination: "\<forall>a. passionProper a \<longrightarrow> overcomesReason a"
  shows "realSorrow sorrow \<and> \<not> passionProper sorrow"
  using assms by metis

lemma necessary_death_within_an_assumption_does_not_necessitate_assuming:
  fixes actual :: "'circumstance"
    and takesOn dies :: "'circumstance \<Rightarrow> bool"
  assumes choice: "takesOn actual"
    and condition: "\<forall>w. takesOn w \<longrightarrow> dies w"
    and free: "\<exists>w. \<not> takesOn w"
  shows "dies actual \<and> \<not> (\<forall>w. takesOn w)"
  using assms by metis

lemma natural_aversion_and_settled_assent_have_distinct_ends:
  fixes death :: "'event"
    and naturallyAverted accepts occurs :: "'event \<Rightarrow> bool"
  assumes cup: "naturallyAverted death"
    and submission: "accepts death"
    and passion: "occurs death"
  shows "(\<exists>e. accepts e \<and> occurs e) \<and> \<not> (\<forall>e. naturallyAverted e \<longrightarrow> \<not> accepts e)"
  using assms by metis

lemma increased_immunity_does_not_imply_increased_holiness:
  fixes before after :: "'state"
    and passible :: "'state \<Rightarrow> bool"
    and holiness :: "'state \<Rightarrow> 'measure"
    and full :: "'measure"
  assumes passion: "passible before"
    and impassible: "\<not> passible after"
    and first: "holiness before = full"
    and second: "holiness after = full"
  shows "before \<noteq> after \<and> holiness before = holiness after"
  using assms by metis

lemma received_love_of_the_passion_leads_to_release:
  fixes receivesPledge lovesGod released :: "'human \<Rightarrow> bool"
  assumes arousal: "\<forall>p. receivesPledge p \<longrightarrow> lovesGod p"
    and justification: "\<forall>p. lovesGod p \<longrightarrow> released p"
  shows "\<forall>p. receivesPledge p \<longrightarrow> released p"
  using assms by metis

lemma common_power_and_singular_mediation:
  fixes father :: "'person"
    and redeemingPower mediates incarnate :: "'person \<Rightarrow> bool"
  assumes common: "redeemingPower father"
    and personal: "\<not> incarnate father"
    and office: "\<forall>p. mediates p \<longrightarrow> incarnate p"
  shows "\<exists>p. redeemingPower p \<and> \<not> mediates p"
  using assms by metis

lemma seizure_of_the_innocent_has_no_title_by_debt:
  fixes christ :: "'person"
    and seized owesDeath entitledByDebt :: "'person \<Rightarrow> bool"
  assumes death: "seized christ"
    and innocent: "\<not> owesDeath christ"
    and title: "\<forall>p. entitledByDebt p \<longrightarrow> owesDeath p"
  shows "\<exists>p. seized p \<and> \<not> entitledByDebt p"
  using assms by metis

end
