theory Moral_Judicial_Law
  imports Moral_Ceremonial_Obligation
begin

lemma judicial_determinations_involve_institution_and_interpersonal_justice:
  fixes interpersonal instituted naturalNecessity judicial :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "interpersonal p"
    "instituted p \<and> \<not> naturalNecessity p"
    "\<forall> x. interpersonal x \<longrightarrow> instituted x \<longrightarrow> \<not> naturalNecessity x \<longrightarrow> judicial x"
  shows "judicial p"
  using assms by blast

lemma a_judicial_rule_can_be_figurative_by_consequence:
  fixes orders :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and figures :: "'c \<Rightarrow> bool"
    and figurativeByConsequence :: "'p \<Rightarrow> bool"
    and p :: "'p"
    and polity :: "'c"
  assumes "orders p polity"
    "figures polity"
    "\<forall> x c. orders x c \<longrightarrow> figures c \<longrightarrow> figurativeByConsequence x"
  shows "figurativeByConsequence p"
  using assms by blast

lemma particular_judicial_content_can_be_reenacted_under_new_authority:
  fixes currentlyMosaic newlyEnacted currentlyBinding :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<not> currentlyMosaic p"
    "newlyEnacted p"
    "\<forall> x. newlyEnacted x \<longrightarrow> currentlyBinding x"
  shows "currentlyBinding p \<and> \<not> currentlyMosaic p"
  using assms by blast

lemma the_division_of_judicial_law_follows_social_relations:
  fixes governance citizens foreigners household judicialDomain :: "'r \<Rightarrow> bool"
    and r :: "'r"
  assumes "governance r \<or> citizens r \<or> foreigners r \<or> household r"
    "\<forall> x. governance x \<longrightarrow> judicialDomain x"
    "\<forall> x. citizens x \<longrightarrow> judicialDomain x"
    "\<forall> x. foreigners x \<longrightarrow> judicialDomain x"
    "\<forall> x. household x \<longrightarrow> judicialDomain x"
  shows "judicialDomain r"
  using assms by blast

end
