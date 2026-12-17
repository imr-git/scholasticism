theory Aquinas_NaturalLoveAnIntellectualNatureAndThePriorityOfKnowledge
  imports Aquinas_IntellectualLoveJoyAndTheNamesOfTheSensitivePassions Moral_Love_Causes Angelic_Nature_And_Fault
begin

lemma classifying_angelic_love_as_intellectual_excludes_only_the_kind_of_natural_love_defined_to_lack_cognition:
  fixes angelicLove :: "'kind"
    and intellectual merelyNatural cognitivelyDirected :: "'kind \<Rightarrow> bool"
  assumes "intellectual angelicLove"
    "\<forall> x. intellectual x \<longrightarrow> cognitivelyDirected x"
    "\<forall> x. merelyNatural x \<longrightarrow> \<not> cognitivelyDirected x"
  shows "\<not> merelyNatural angelicLove \<and> cognitivelyDirected angelicLove"
  using assms by blast

lemma an_argument_from_agency_to_the_absence_of_natural_inclination_needs_to_exclude_every_received_principle_of_free_action:
  fixes angel :: "'person"
    and acts received purePassivity :: "'person \<Rightarrow> bool"
  assumes "acts angel"
    "\<forall> x. purePassivity x \<longrightarrow> \<not> acts x"
    "\<forall> x. received x \<longrightarrow> purePassivity x"
  shows "\<not> purePassivity angel \<and> \<not> received angel"
  using assms by blast

lemma making_charity_exhaust_all_right_love_and_fault_exhaust_all_other_love_would_exclude_natural_love_under_the_proposed_division:
  fixes natural :: "'kind"
    and naturalLove charity fault :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. naturalLove x \<longrightarrow> charity x \<or> fault x"
    "\<not> charity natural"
    "\<not> fault natural"
  shows "\<not> naturalLove natural"
  using assms by blast

lemma the_impossibility_of_loving_a_wholly_unknown_good_does_not_make_every_naturally_known_good_an_actually_loved_good:
  fixes angel :: "'person"
    and unknown known :: "'kind"
    and loves presented understood :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> a g. loves a g \<longrightarrow> presented a g"
    "\<forall> a g. presented a g \<longrightarrow> understood a g"
    "\<not> understood angel unknown"
    "understood angel known \<and> \<not> loves angel known"
  shows "\<not> loves angel unknown \<and> \<not> (\<forall> x. understood angel x \<longrightarrow> loves angel x)"
  using knowledge_required_for_elicited_love[where loves=loves and presented=presented and apprehended=understood and p=angel and g=unknown] assms by blast

lemma an_intellectual_nature_can_retain_its_natural_inclination_and_exercise_it_through_the_will:
  fixes angel :: "'person"
    and angelic intellectual inclined naturalLove exercisedByWill :: "'person \<Rightarrow> bool"
  assumes "angelic angel"
    "\<forall> x. angelic x \<longrightarrow> intellectual x \<and> inclined x"
    "\<forall> x. intellectual x \<longrightarrow> inclined x \<longrightarrow> naturalLove x"
    "\<forall> x. intellectual x \<longrightarrow> naturalLove x \<longrightarrow> exercisedByWill x"
  shows "naturalLove angel \<and> exercisedByWill angel"
  using natural_love_in_an_intellectual_nature[where angel=angelic and intellectual=intellectual and naturalInclination=inclined and naturalLove=naturalLove] assms by blast

lemma natural_as_a_common_feature_and_natural_as_the_lowest_member_of_the_list_have_different_extensions:
  fixes angel :: "'person"
    and inclination bare intellect :: "'person \<Rightarrow> bool"
  assumes "inclination angel \<and> intellect angel"
    "\<forall> x. bare x \<longleftrightarrow> inclination x \<and> \<not> intellect x"
  shows "inclination angel \<and> \<not> bare angel \<and> \<not> (\<forall> x. inclination x \<longrightarrow> bare x)"
  using assms by blast

lemma an_agent_can_receive_the_inclination_it_acts_through_and_still_be_the_agent_of_its_own_choice:
  fixes creator angel :: "'person"
    and inclination course :: "'kind"
    and bestows :: "'person \<Rightarrow> 'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and chooses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bestows creator inclination angel"
    "chooses angel course"
    "creator \<noteq> angel"
  shows "(\<exists> a. a \<noteq> angel \<and> bestows a inclination angel) \<and> \<not> (\<forall> x. (\<exists> a i. bestows a i x) \<longrightarrow> (\<forall> c. \<not> chooses x c))"
  using assms by blast

lemma a_right_love_grounded_in_nature_can_be_distinguished_from_meritorious_love_without_settling_when_grace_was_bestowed:
  fixes angel :: "'person"
    and origin maker fellows loves merit grace right :: "'person \<Rightarrow> bool"
  assumes "origin angel \<and> maker angel \<and> fellows angel \<and> loves angel"
    "\<not> grace angel"
    "\<forall> x. merit x \<longrightarrow> grace x"
    "\<forall> x. origin x \<longrightarrow> maker x \<longrightarrow> fellows x \<longrightarrow> loves x \<longrightarrow> right x"
  shows "(loves angel \<and> right angel) \<and> \<not> merit angel"
  using natural_knowledge_and_love_can_precede_the_grace_required_for_merit[where a=angel and knows_origin=origin and knows_maker=maker and knows_fellows=fellows and loves=loves and meritorious=merit and grace=grace] assms by blast

end
