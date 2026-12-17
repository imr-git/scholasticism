theory The_Spirit_Of_Wisdom_And_The_Gift_Of_Languages
  imports Moral_Habit_Causes Aquinas_WorldGovernance Speech_Across_Languages Relevant_Qualifications_And_Stewardship_Of_Office_Disputed
begin

lemma the_scriptural_gift_of_wisdom_and_understanding_supplies_a_recipient_of_an_infused_habit:
  fixes bestows infused :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and habit :: "'g \<Rightarrow> bool"
  assumes "bestows person wisdom \<and> bestows person understanding" "habit wisdom \<and> habit understanding"
    "\<forall>p g. bestows p g \<longrightarrow> habit g \<longrightarrow> infused p g"
  shows "infused person wisdom \<and> infused person understanding \<and> (\<exists>p g. habit g \<and> infused p g)"
  using assms by blast

lemma a_habit_proportioned_to_supernatural_beatitude_cannot_be_explained_by_ordinary_practice_alone:
  fixes disposesTo :: "'h \<Rightarrow> 'e \<Rightarrow> bool" and beyond :: "'e \<Rightarrow> bool"
    and exceeds infused byPracticeAlone :: "'h \<Rightarrow> bool"
  assumes orientation: "disposesTo h endGood" and highEnd: "beyond endGood"
    and proportion: "\<forall>x e. disposesTo x e \<longrightarrow> beyond e \<longrightarrow> exceeds x"
    and origin: "\<forall>x. exceeds x \<longrightarrow> infused x" and limit: "\<forall>x. byPracticeAlone x \<longrightarrow> \<not> exceeds x"
  shows "infused h \<and> \<not> byPracticeAlone h"
proof -
  have gift: "infused h"
    by (rule Moral_Habit_Causes.supernatural_end_requires_infused_habits
      [where disposesTo=disposesTo and exceedsEnd=beyond and exceedsHabit=exceeds and infused=infused and h=h and blessedness=endGood,
       OF orientation highEnd proportion origin])
  show ?thesis using gift orientation highEnd proportion limit by blast
qed

lemma a_normally_teachable_kind_of_knowledge_can_be_given_without_its_usual_teaching:
  fixes kind :: "'e \<Rightarrow> 'k" and learnable :: "'k \<Rightarrow> bool" and usual given inOrder :: "'e \<Rightarrow> bool"
  assumes shared: "kind lesson = kind gift" and teachable: "learnable (kind lesson)"
    and ordinary: "usual lesson" and extraordinary: "\<not> usual gift" and direct: "given gift"
    and ordering: "\<forall>e. given e \<longrightarrow> inOrder e"
  shows "learnable (kind gift) \<and> inOrder gift \<and> lesson \<noteq> gift \<and> \<not> (\<forall>e. learnable (kind e) \<longrightarrow> usual e)"
proof -
  have governed: "\<not> usual gift \<and> inOrder gift"
    by (rule Aquinas_WorldGovernance.an_effect_can_exceed_the_order_of_secondary_causes
      [where effect=gift and withinCustom=usual and producedByFirst=given and withinDivineOrder=inOrder, OF extraordinary direct ordering])
  show ?thesis using governed shared teachable ordinary by metis
qed

lemma a_gratuitous_gift_to_one_person_does_not_create_a_claim_to_it_in_every_person:
  fixes gratuitous alreadyOwed settlesDebt :: "'g \<Rightarrow> bool" and receives :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes free_gift: "gratuitous gift" and offered: "receives first gift" and different: "\<not> receives second gift"
    and freedom: "\<forall>g. gratuitous g \<longrightarrow> \<not> alreadyOwed g" and justice: "\<forall>g. settlesDebt g \<longrightarrow> alreadyOwed g"
  shows "\<not> settlesDebt gift \<and> first \<noteq> second \<and> \<not> (\<forall>p. receives p gift)"
proof -
  have free_title: "gratuitous gift \<and> \<not> settlesDebt gift"
    by (rule Relevant_Qualifications_And_Stewardship_Of_Office_Disputed.a_gratuitous_divine_gift_and_an_amount_owed_in_justice_have_different_conditions_of_claim
      [where gratuitous=gratuitous and alreadyOwed=alreadyOwed and settlesDebt=settlesDebt and grace=gift, OF free_gift freedom justice])
  show ?thesis using free_title offered different by metis
qed

lemma preserving_the_recipient_does_not_require_that_its_own_power_produce_every_perfection:
  fixes received fitting naturallyProductive :: "'g \<Rightarrow> bool"
  assumes "received gift" "\<forall>g. received g \<longrightarrow> fitting g" "\<not> naturallyProductive gift"
  shows "fitting gift \<and> \<not> (\<forall>g. fitting g \<longrightarrow> naturallyProductive g) \<and> \<not> (\<forall>g. received g \<longrightarrow> naturallyProductive g)"
  using assms by blast

lemma provision_for_each_hearers_language_can_make_a_universal_teaching_mission_effective:
  fixes understands speaks :: "'n \<Rightarrow> 'l \<Rightarrow> bool" and accessible studiedFor :: "'n \<Rightarrow> bool"
  assumes communication: "\<forall>n. \<exists>l. speaks n l \<and> understands n l"
    and accessRule: "\<forall>n l. speaks n l \<longrightarrow> understands n l \<longrightarrow> accessible n" and unstudied: "\<not> studiedFor witness"
  shows "(\<forall>n. accessible n) \<and> \<not> (\<forall>n. accessible n \<longrightarrow> studiedFor n)"
proof -
  have reach: "\<forall>n. accessible n"
    by (rule Speech_Across_Languages.a_universal_teaching_mission_requires_a_means_of_reaching_each_hearer
      [where speaks=speaks and understands=understands and accessible=accessible, OF communication accessRule])
  show ?thesis using reach unstudied by blast
qed

lemma strengthening_one_retained_habit_does_not_generate_a_second_habit_of_the_same_species:
  fixes species :: "'h \<Rightarrow> 'k" and before after :: "'h \<Rightarrow> bool" and initial final :: "'h \<Rightarrow> nat"
  assumes "before h" "\<forall>x. before x \<longrightarrow> after x" "initial h < final h"
    "\<forall>x y. after x \<longrightarrow> after y \<longrightarrow> species x = species y \<longrightarrow> x = y"
  shows "after h \<and> initial h < final h \<and> \<not> (\<exists>other. after other \<and> species other = species h \<and> other \<noteq> h)"
  using assms by blast

lemma geometrical_knowledge_can_have_the_same_specific_kind_under_different_origins:
  "\<exists>subject :: bool \<Rightarrow> bool. \<exists>species :: bool \<Rightarrow> unit. \<exists>byStudy :: bool \<Rightarrow> bool.
    subject True \<noteq> subject False \<and> species True = species False \<and> byStudy True \<and> \<not> byStudy False"
  by (rule exI[of _ "\<lambda>p. p"], rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>p. p"], simp)

end

