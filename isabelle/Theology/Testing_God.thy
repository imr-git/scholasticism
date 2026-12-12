theory Testing_God
  imports Observance_And_Causal_Grounds
begin

lemma reliance_in_genuine_need_differs_from_an_unnecessary_test:
  fixes ordinaryMeansUnavailable hasGroundForReliance gratuitousTrial :: "'a \<Rightarrow> bool"
    and need :: "'a"
  assumes "ordinaryMeansUnavailable need"
    "\<forall> a. ordinaryMeansUnavailable a \<longrightarrow> hasGroundForReliance a"
    "\<forall> a. gratuitousTrial a \<longrightarrow> \<not> hasGroundForReliance a"
  shows "\<not> gratuitousTrial need"
  using assms by blast

lemma a_sign_asked_for_others_need_not_express_personal_doubt:
  fixes asksForManifestation seeksToResolveOwnDoubt personalTrial :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "asksForManifestation petition"
    "\<not> seeksToResolveOwnDoubt petition"
    "\<forall> a. personalTrial a \<longrightarrow> seeksToResolveOwnDoubt a"
  shows "\<exists> a. asksForManifestation a \<and> \<not> personalTrial a"
  using assms by blast

lemma putting_divine_excellence_on_trial_conflicts_with_reverence:
  fixes putsDivineExcellenceOnTrial irreverent opposesReligion :: "'a \<Rightarrow> bool"
    and demand :: "'a"
  assumes "putsDivineExcellenceOnTrial demand"
    "\<forall> a. putsDivineExcellenceOnTrial a \<longrightarrow> irreverent a"
    "\<forall> a. irreverent a \<longrightarrow> opposesReligion a"
  shows "opposesReligion demand"
  using assms by blast

lemma professing_contrary_error_and_professing_doubt_differ_in_gravity:
  fixes manifestsSettledError manifestsDoubt :: "'a \<Rightarrow> bool"
    and furtherFromReverence graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and superstition trial :: "'a"
  assumes "manifestsSettledError superstition"
    "manifestsDoubt trial"
    "\<forall> a c. manifestsSettledError a \<longrightarrow> manifestsDoubt c \<longrightarrow> furtherFromReverence a c"
    "\<forall> a c. furtherFromReverence a c \<longrightarrow> graver a c"
  shows "graver superstition trial"
  using assms by blast

end
