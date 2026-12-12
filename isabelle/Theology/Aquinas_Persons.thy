theory Aquinas_Persons
  imports Aquinas_Processions
begin

lemma person_as_rational_individual_substance:
  fixes hypostasis rational governsActs person :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. rational x \<longrightarrow> governsActs x)"
      "(\<forall> x. hypostasis x \<longrightarrow> rational x \<longrightarrow> governsActs x \<longrightarrow> person x)"
  shows "(\<forall> x. hypostasis x \<longrightarrow> rational x \<longrightarrow> person x \<and> governsActs x)"
  using assms by blast

lemma person_adds_rationality_to_hypostasis:
  fixes person hypostasis rational subsists :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. person x \<longleftrightarrow> hypostasis x \<and> rational x)"
      "(\<forall> x. hypostasis x \<longrightarrow> subsists x)"
  shows "(\<forall> x. person x \<longrightarrow> subsists x \<and> hypostasis x \<and> rational x)"
  using assms by blast

lemma person_applies_eminently_to_divine_subsistence:
  fixes god :: "'e"
    and independent intellectual perfectMode personal :: "'e \<Rightarrow> bool"
  assumes "independent god"
      "intellectual god"
      "(\<forall> x. independent x \<longrightarrow> intellectual x \<longrightarrow> perfectMode x)"
      "(\<forall> x. perfectMode x \<longrightarrow> personal x)"
  shows "perfectMode god \<and> personal god"
  using assms by blast

lemma divine_person_signifies_subsisting_relation:
  fixes personal subsistent :: "'e \<Rightarrow> bool"
    and constitutes :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and relational :: "'f \<Rightarrow> bool"
  assumes "(\<forall> p. personal p \<longrightarrow> subsistent p)"
      "(\<forall> p. personal p \<longrightarrow> (\<exists> r. constitutes r p))"
      "(\<forall> r p. constitutes r p \<longrightarrow> relational r)"
  shows "(\<forall> p. personal p \<longrightarrow> subsistent p \<and> (\<exists> r. relational r \<and> constitutes r p))"
  using assms by blast

lemma plurality_of_subsisting_relations:
  fixes father son :: "'e"
    and opposes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and subsistentRelation personal :: "'e \<Rightarrow> bool"
  assumes "opposes father son"
      "(\<forall> p. \<not> opposes p p)"
      "subsistentRelation father"
      "subsistentRelation son"
      "(\<forall> p. subsistentRelation p \<longrightarrow> personal p)"
  shows "(\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q)"
  using assms by blast

lemma three_persons_from_the_opposed_origins:
  fixes father son spirit :: "'e"
    and personal paternity filiation spirates proceeds :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. personal x \<longrightarrow> paternity x \<or> filiation x \<or> spirates x \<or> proceeds x)"
      "(\<forall> x. paternity x \<longrightarrow> x = father)"
      "(\<forall> x. filiation x \<longrightarrow> x = son)"
      "(\<forall> x. spirates x \<longrightarrow> x = father \<or> x = son)"
      "(\<forall> x. proceeds x \<longrightarrow> x = spirit)"
      "personal father \<and> personal son \<and> personal spirit"
      "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(personal father \<and> personal son \<and> personal spirit) \<and> (father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit) \<and> ((\<forall> x. personal x \<longrightarrow> x = father \<or> x = son \<or> x = spirit))"
  using assms by blast

lemma numerical_plurality_of_undivided_subjects:
  fixes a b :: "'e"
    and personal divided :: "'e \<Rightarrow> bool"
  assumes "personal a"
      "personal b"
      "a \<noteq> b"
      "(\<forall> p. personal p \<longrightarrow> \<not> divided p)"
  shows "(\<exists> p q. p \<noteq> q \<and> \<not> divided p \<and> \<not> divided q)"
  using assms by blast

lemma one_account_common_to_distinct_persons:
  fixes father son spirit :: "'e"
    and divineEssence :: "'f"
    and nature :: "'e \<Rightarrow> 'f"
    and subsists :: "'e \<Rightarrow> bool"
  assumes "nature father = divineEssence \<and> nature son = divineEssence \<and> nature spirit = divineEssence"
      "subsists father \<and> subsists son \<and> subsists spirit"
  shows "(\<forall> p. p = father \<or> p = son \<or> p = spirit \<longrightarrow> subsists p \<and> nature p = divineEssence)"
  using assms by blast

lemma trinity_adds_a_determinate_number_to_plurality:
  fixes father son spirit :: "'e"
    and person :: "'e \<Rightarrow> bool"
  assumes "person father \<and> person son \<and> person spirit"
      "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
      "(\<forall> p. person p \<longrightarrow> p = father \<or> p = son \<or> p = spirit)"
  shows "((\<exists> a b. person a \<and> person b \<and> a \<noteq> b)) \<and> ((\<forall> p. person p \<longrightarrow> p \<noteq> father \<longrightarrow> p \<noteq> son \<longrightarrow> p = spirit))"
  using assms by blast

lemma another_person_with_the_same_nature:
  fixes son father :: "'e"
    and nature :: "'e \<Rightarrow> 'f"
    and opposes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "opposes son father"
      "(\<forall> x. \<not> opposes x x)"
      "nature son = nature father"
  shows "son \<noteq> father \<and> \<not> nature son \<noteq> nature father"
  using assms by blast

lemma alone_can_exclude_nondivine_subjects:
  fixes god :: "'e"
    and divine eternal :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. eternal x \<longrightarrow> divine x)"
      "eternal god"
  shows "eternal god \<and> ((\<forall> x. \<not> divine x \<longrightarrow> \<not> eternal x))"
  using assms by blast

lemma father_alone_excludes_the_divine_son:
  fixes son father :: "'e"
    and divine :: "'e \<Rightarrow> bool"
  assumes "divine son"
      "son \<noteq> father"
  shows "\<not> ((\<forall> x. divine x \<longrightarrow> x = father))"
  using assms by blast

lemma natural_knowledge_reaches_common_causality:
  fixes byEffects properToPerson shared :: "'e \<Rightarrow> bool"
  assumes "(\<forall> t. byEffects t \<longrightarrow> shared t)"
      "(\<forall> t. properToPerson t \<longrightarrow> \<not> shared t)"
  shows "(\<forall> t. properToPerson t \<longrightarrow> \<not> byEffects t)"
  using assms by blast

lemma distinct_notions_of_a_single_person:
  fixes father :: "'e"
    and begetting spirating :: "'f"
    and knownBy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and termOf :: "'f \<Rightarrow> 'e"
    and son spirit :: "'e"
  assumes "knownBy father begetting"
      "knownBy father spirating"
      "termOf begetting = son"
      "termOf spirating = spirit"
      "son \<noteq> spirit"
  shows "knownBy father begetting \<and> knownBy father spirating \<and> begetting \<noteq> spirating"
  using assms by metis

lemma notions_shared_and_person_constituting:
  fixes father son :: "'e"
    and spiration paternity :: "'f"
    and belongs :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and proper :: "'f \<Rightarrow> bool"
  assumes "belongs spiration father \<and> belongs spiration son"
      "father \<noteq> son"
      "(\<forall> n. proper n \<longleftrightarrow> ((\<forall> x y. belongs n x \<longrightarrow> belongs n y \<longrightarrow> x = y)))"
      "(\<forall> x. belongs paternity x \<longrightarrow> x = father)"
  shows "\<not> proper spiration \<and> proper paternity"
  using assms by metis

lemma recognized_consequences_for_revealed_faith:
  fixes holds received :: "'e \<Rightarrow> bool"
    and acceptsConsequence against :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> p q. holds p \<longrightarrow> acceptsConsequence p q \<longrightarrow> holds q)"
  shows "(\<forall> p q. holds p \<longrightarrow> acceptsConsequence p q \<longrightarrow> ((\<exists> d. received d \<and> against q d)) \<longrightarrow> (\<exists> d. holds q \<and> received d \<and> against q d))"
  using assms by blast

end
