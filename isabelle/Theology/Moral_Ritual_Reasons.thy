theory Moral_Ritual_Reasons
  imports Moral_Ceremonies
begin

lemma a_rite_ordered_by_wisdom_admits_a_reason_from_its_end:
  fixes wise :: "'r \<Rightarrow> bool"
    and directs suitable :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and rite :: "'r"
  assumes "wise rite"
    "\<forall> x. wise x \<longrightarrow> (\<exists> e. directs x e)"
    "\<forall> x e. wise x \<longrightarrow> directs x e \<longrightarrow> suitable x e"
  shows "\<exists> e. directs rite e \<and> suitable rite e"
  using assms by blast

lemma a_rite_can_admit_literal_and_figurative_reasons:
  fixes servesWorship signifiesChrist literalReason figurativeReason :: "'r \<Rightarrow> bool"
    and rite :: "'r"
  assumes "servesWorship rite \<and> signifiesChrist rite"
    "\<forall> x. servesWorship x \<longrightarrow> literalReason x"
    "\<forall> x. signifiesChrist x \<longrightarrow> figurativeReason x"
  shows "literalReason rite \<and> figurativeReason rite"
  using assms by blast

lemma the_reality_signified_guides_the_reading_of_sacrifice:
  fixes figures :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and readFrom :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and offering :: "'r"
    and christSacrifice :: "'e"
  assumes "figures offering christSacrifice"
    "\<forall> x e. figures x e \<longrightarrow> readFrom x e"
  shows "\<exists> e. figures offering e \<and> readFrom offering e"
  using assms by blast

lemma setting_apart_sacred_things_can_serve_reverence:
  fixes setApart markedForHonor supportsReverence :: "'r \<Rightarrow> bool"
    and vessel :: "'r"
  assumes "setApart vessel"
    "\<forall> x. setApart x \<longrightarrow> markedForHonor x"
    "\<forall> x. markedForHonor x \<longrightarrow> supportsReverence x"
  shows "supportsReverence vessel"
  using assms by blast

lemma consecratory_rites_differ_by_office_and_condition:
  fixes condition :: "'r \<Rightarrow> 'c"
    and initiation purification :: "'r"
  assumes "condition initiation \<noteq> condition purification"
  shows "initiation \<noteq> purification"
  using assms by metis

lemma distinctive_observance_and_figurative_reading_can_coexist:
  fixes distinguishesPeople servesWorship figuresLife :: "'r \<Rightarrow> bool"
    and r :: "'r"
  assumes "distinguishesPeople r"
    "\<forall> x. distinguishesPeople x \<longrightarrow> servesWorship x"
    "figuresLife r"
  shows "servesWorship r \<and> figuresLife r"
  using assms by blast

end
