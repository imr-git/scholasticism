theory Moral_Fear_Objects
  imports Moral_Fear
begin

lemma fear_of_losing_a_loved_good:
  fixes fears :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and loves :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and deprives :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and endangered :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and harm :: "'e"
    and g :: "'g"
  assumes "fears p harm"
    "loves p g"
    "deprives harm g"
    "\<forall> x e y. fears x e \<longrightarrow> deprives e y \<longrightarrow> endangered x y"
  shows "loves p g \<and> endangered p g"
  using assms by blast

lemma natural_death_when_it_seems_remote:
  fixes knowsDeath imaginesNear fearsDeath :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "knowsDeath p"
    "\<not> imaginesNear p"
    "\<forall> x. fearsDeath x \<longrightarrow> imaginesNear x"
  shows "knowsDeath p \<and> \<not> fearsDeath p"
  using assms by blast

lemma fault_as_voluntary_is_not_feared_as_external:
  fixes entirelyVoluntary easilyAvoided feared :: "'e \<Rightarrow> bool"
    and fault :: "'e"
  assumes "entirelyVoluntary fault"
    "\<forall> x. entirelyVoluntary x \<longrightarrow> easilyAvoided x"
    "\<forall> x. feared x \<longrightarrow> \<not> easilyAvoided x"
  shows "\<not> feared fault"
  using assms by blast

lemma fear_can_itself_be_feared_under_exterior_aspect:
  fixes uncontrolledImminent requiresResistance feared :: "'e \<Rightarrow> bool"
    and occasion :: "'e"
  assumes "uncontrolledImminent occasion"
    "\<forall> x. uncontrolledImminent x \<longrightarrow> requiresResistance x"
    "\<forall> x. requiresResistance x \<longrightarrow> feared x"
  shows "\<exists> e. uncontrolledImminent e \<and> feared e"
  using assms by blast

lemma surprise_removes_time_to_prepare:
  fixes sudden prepared readilyResisted :: "'e \<Rightarrow> bool"
    and e :: "'e"
  assumes "sudden e"
    "\<forall> x. sudden x \<longrightarrow> \<not> prepared x"
    "\<forall> x. readilyResisted x \<longrightarrow> prepared x"
  shows "\<not> readilyResisted e"
  using assms by blast

lemma irremediability_increases_fear_by_duration:
  fixes irremediable lasting graver moreFeared :: "'e \<Rightarrow> bool"
    and e :: "'e"
  assumes "irremediable e"
    "\<forall> x. irremediable x \<longrightarrow> lasting x"
    "\<forall> x. lasting x \<longrightarrow> graver x"
    "\<forall> x. graver x \<longrightarrow> moreFeared x"
  shows "moreFeared e"
  using assms by blast

end
