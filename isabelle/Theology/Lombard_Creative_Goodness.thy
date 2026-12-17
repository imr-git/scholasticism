theory Lombard_Creative_Goodness
  imports Lombard_Intention_And_Power
begin

lemma genesis_excludes_a_second_uncreated_principle:
  fixes creator :: "'being"
    and made uncreated :: "'being \<Rightarrow> bool"
  assumes origin: "\<forall>x. x \<noteq> creator \<longrightarrow> made x"
    and meaning: "\<forall>x. uncreated x \<longrightarrow> \<not> made x"
  shows "\<forall>x. uncreated x \<longrightarrow> x = creator"
  using assms by metis

lemma worship_benefits_the_creature_without_perfecting_god:
  fixes human :: "'creature"
    and understands loves enjoys :: "'creature \<Rightarrow> bool"
    and hasAlready gains :: "'perfection \<Rightarrow> bool"
  assumes rational: "understands human"
    and love: "\<forall>c. understands c \<longrightarrow> loves c"
    and fruition: "\<forall>c. loves c \<longrightarrow> enjoys c"
    and fullness: "\<forall>p. hasAlready p"
    and gain: "\<forall>p. gains p \<longrightarrow> \<not> hasAlready p"
  shows "enjoys human \<and> \<not> (\<exists>p. gains p)"
  using assms by metis

lemma repair_of_angelic_loss_is_not_the_only_end:
  fixes unfallen :: "'history"
    and angelsFell humanEndWilled humansCreated :: "'history \<Rightarrow> bool"
  assumes noFall: "\<not> angelsFell unfallen"
    and primaryEnd: "humanEndWilled unfallen"
    and effectiveWill: "\<forall>h. humanEndWilled h \<longrightarrow> humansCreated h"
  shows "\<not> (\<forall>h. humansCreated h \<longrightarrow> angelsFell h)"
  using assms by metis

end
