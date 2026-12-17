theory Moral_Grace_Divisions
  imports Moral_Essence_Of_Grace
begin

lemma a_gift_for_anothers_benefit_does_not_of_itself_justify_its_recipient:
  fixes bearer beneficiary :: "'g \<Rightarrow> 'p"
    and sanctifiesBearerByOffice :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "beneficiary gift \<noteq> bearer gift"
    "\<forall> g. sanctifiesBearerByOffice g \<longrightarrow> beneficiary g = bearer g"
  shows "\<not> sanctifiesBearerByOffice gift"
  using assms by blast

lemma one_habitual_gift_can_operate_and_cooperate_under_different_effects:
  fixes heals supportsFreeWork operative cooperative :: "'g \<Rightarrow> bool"
    and grace :: "'g"
  assumes "heals grace \<and> supportsFreeWork grace"
    "\<forall> g. heals g \<longrightarrow> operative g"
    "\<forall> g. supportsFreeWork g \<longrightarrow> cooperative g"
  shows "operative grace \<and> cooperative grace"
  using assms by blast

lemma one_effect_can_be_prevenient_and_subsequent_relatively:
  fixes precedes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and healing willing doing :: "'e"
  assumes "precedes healing willing"
    "precedes willing doing"
    "\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z"
  shows "precedes healing willing \<and> precedes willing doing \<and> precedes healing doing"
  using assms by blast

lemma language_and_interpretation_answer_to_different_needs_of_instruction:
  fixes comprehendsWords understandsSense receivesTeaching :: "'a \<Rightarrow> bool"
    and listener :: "'a"
  assumes "comprehendsWords listener"
    "understandsSense listener"
    "\<forall> x. comprehendsWords x \<longrightarrow> understandsSense x \<longrightarrow> receivesTeaching x"
  shows "receivesTeaching listener"
  using assms by blast

lemma sanctifying_grace_has_priority_by_its_end:
  fixes unites prepares :: "'g \<Rightarrow> bool"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and sanctifying charismatic :: "'g"
  assumes "unites sanctifying"
    "prepares charismatic"
    "\<forall> x y. unites x \<longrightarrow> prepares y \<longrightarrow> higher x y"
  shows "higher sanctifying charismatic"
  using assms by blast

end
