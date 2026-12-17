theory Moral_Theological_Virtues
  imports Moral_Cardinal_Virtues
begin

lemma supernatural_end_requires_a_superadded_principle:
  fixes natural :: "'p \<Rightarrow> bool"
    and directs :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and withinNature :: "'g \<Rightarrow> bool"
    and beatitude :: "'g"
  assumes "\<not> withinNature beatitude"
    "\<forall> p g. natural p \<longrightarrow> directs p g \<longrightarrow> withinNature g"
    "\<exists> p. directs p beatitude"
  shows "\<exists> p. directs p beatitude \<and> \<not> natural p"
  using assms by blast

lemma theological_and_natural_virtues_differ_in_species:
  fixes species :: "'h \<Rightarrow> 's"
    and exceedsHumanMeasure :: "'h \<Rightarrow> bool"
    and theological acquired :: "'h"
  assumes "exceedsHumanMeasure theological"
    "\<not> exceedsHumanMeasure acquired"
    "\<forall> x y. species x = species y \<longrightarrow> (exceedsHumanMeasure x \<longleftrightarrow> exceedsHumanMeasure y)"
  shows "species theological \<noteq> species acquired"
  using assms by metis

lemma faith_hope_and_charity_supply_three_operations:
  fixes assents tends unites :: "'p \<Rightarrow> bool"
    and faith hope charity :: "'p"
  assumes "assents faith"
    "tends hope"
    "unites charity"
    "\<forall> x. tends x \<longrightarrow> \<not> assents x"
    "\<not> unites hope"
  shows "faith \<noteq> hope \<and> hope \<noteq> charity"
  using assms by metis

lemma generation_and_perfection_have_different_orders:
  fixes generatedEarlier morePerfect :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and faith hope charity :: "'a"
  assumes "generatedEarlier faith hope"
    "generatedEarlier hope charity"
    "\<forall> x y z. generatedEarlier x y \<longrightarrow> generatedEarlier y z \<longrightarrow> generatedEarlier x z"
    "morePerfect charity faith \<and> morePerfect charity hope"
  shows "generatedEarlier faith charity \<and> morePerfect charity faith \<and> morePerfect charity hope"
  using assms by blast

end
