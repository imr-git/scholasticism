theory Moral_Movers
  imports Moral_Objects
begin

lemma intellect_specifies_will:
  fixes presents :: "'f \<Rightarrow> 'g \<Rightarrow> bool"
    and specifies exercises :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and underUniversal :: "'f \<Rightarrow> bool"
    and intellect will subordinate :: "'f"
    and object :: "'g"
  assumes "presents intellect object"
    "\<forall> f g. presents f g \<longrightarrow> specifies f will"
    "underUniversal subordinate"
    "\<forall> f. underUniversal f \<longrightarrow> exercises will f"
  shows "specifies intellect will \<and> exercises will subordinate"
  using assms by blast

lemma passion_changes_apparent_suitability:
  fixes suitable movesAsObject :: "'state \<Rightarrow> 'g \<Rightarrow> bool"
    and anger calm :: "'state"
    and option :: "'g"
  assumes "suitable anger option \<and> \<not> suitable calm option"
    "\<forall> s g. movesAsObject s g \<longleftrightarrow> suitable s g"
  shows "movesAsObject anger option \<and> \<not> movesAsObject calm option"
  using assms by blast

lemma willed_end_moves_will_to_means:
  fixes wills :: "'g \<Rightarrow> bool"
    and deliberated selfMovesToward :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and health physician :: "'g"
  assumes "wills health"
    "deliberated health physician"
    "\<forall> e m. wills e \<longrightarrow> deliberated e m \<longrightarrow> selfMovesToward e m"
  shows "\<exists> e. wills e \<and> selfMovesToward e physician"
  using assms by blast

lemma first_volition_needs_an_exterior_mover:
  fixes prior :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and selfMoved externallyMoved :: "'act \<Rightarrow> bool"
    and firstAct :: "'act"
  assumes "\<forall> x. \<not> prior x firstAct"
    "\<forall> x. selfMoved x \<longrightarrow> (\<exists> y. prior y x)"
    "selfMoved firstAct \<or> externallyMoved firstAct"
  shows "externallyMoved firstAct"
  using assms by blast

lemma bodily_causes_cannot_directly_move_will:
  fixes body immaterial :: "'entity \<Rightarrow> bool"
    and direct :: "'entity \<Rightarrow> 'entity \<Rightarrow> bool"
    and star will :: "'entity"
  assumes "body star"
    "immaterial will"
    "\<forall> x y. body x \<longrightarrow> direct x y \<longrightarrow> body y"
    "\<forall> x. immaterial x \<longrightarrow> \<not> body x"
  shows "\<not> direct star will"
  using assms by blast

lemma creator_alone_moves_will_from_within:
  fixes givesVoluntaryMotion causesWill createsRationalSoul :: "'agent \<Rightarrow> bool"
    and god mover :: "'agent"
  assumes "\<forall> x. givesVoluntaryMotion x \<longrightarrow> causesWill x"
    "\<forall> x. causesWill x \<longrightarrow> createsRationalSoul x"
    "\<forall> x. createsRationalSoul x \<longrightarrow> x = god"
    "givesVoluntaryMotion mover"
  shows "mover = god"
  using assms by blast

end
