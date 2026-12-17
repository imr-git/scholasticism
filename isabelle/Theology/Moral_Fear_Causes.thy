theory Moral_Fear_Causes
  imports Moral_Fear_Objects
begin

lemma love_disposes_agent_to_fear_loss:
  fixes loves :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and deprives :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and appearsHarmful fears :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and impending :: "'e \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
    and e :: "'e"
  assumes "loves p g"
    "deprives e g"
    "impending e"
    "\<forall> x y z. loves x y \<longrightarrow> deprives z y \<longrightarrow> appearsHarmful x z"
    "\<forall> x z. appearsHarmful x z \<longrightarrow> impending z \<longrightarrow> fears x z"
  shows "fears p e"
  using assms by blast

lemma weakness_in_subject_and_strength_in_source:
  fixes weak :: "'p \<Rightarrow> bool"
    and strong :: "'e \<Rightarrow> bool"
    and difficultToRepel canInflict :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and p :: "'p"
    and e :: "'e"
  assumes "weak p"
    "strong e"
    "\<forall> x y. weak x \<longrightarrow> strong y \<longrightarrow> difficultToRepel x y"
    "\<forall> x y. strong y \<longrightarrow> canInflict x y"
  shows "difficultToRepel p e \<and> canInflict p e"
  using assms by blast

end
