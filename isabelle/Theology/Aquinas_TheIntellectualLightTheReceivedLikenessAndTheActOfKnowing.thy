theory Aquinas_TheIntellectualLightTheReceivedLikenessAndTheActOfKnowing
  imports Aquinas_ContactDesireAndTheTimeOfBodilyMovement
begin

lemma an_act_of_understanding_can_remain_in_its_subject_while_the_subject_receives_its_capacity_from_another:
  fixes mind giver :: "'being"
    and thought :: "'act"
    and inSubject :: "'act \<Rightarrow> 'being \<Rightarrow> bool"
    and empowers :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "inSubject thought mind"
    "empowers giver mind"
    "giver \<noteq> mind"
  shows "(inSubject thought mind \<and> (\<exists> a. a \<noteq> mind \<and> empowers a mind)) \<and> \<not> (\<forall> a. empowers a mind \<longrightarrow> a = mind)"
  using assms by blast

lemma an_intellectual_light_present_in_a_learner_does_not_supply_every_missing_determinate_likeness:
  fixes learner :: "'mind"
    and question :: "'object"
    and light :: "'mind \<Rightarrow> bool"
    and hasLikeness knows :: "'mind \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "light learner"
    "\<not> hasLikeness learner question"
    "\<forall> m item. knows m item \<longrightarrow> hasLikeness m item"
  shows "(light learner \<and> \<not> knows learner question) \<and> \<not> (\<forall> m item. light m \<longrightarrow> knows m item)"
  using assms by blast

lemma an_intellect_may_be_moved_by_a_cause_which_it_cannot_comprehend_as_an_object:
  fixes god mind :: "'being"
    and bestows moves knowsEssence :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "bestows god mind"
    "\<forall> a b. bestows a b \<longrightarrow> moves a b"
    "\<not> knowsEssence mind god"
  shows "(moves god mind \<and> \<not> knowsEssence mind god) \<and> \<not> (\<forall> a b. moves a b \<longrightarrow> knowsEssence b a)"
  using assms by blast

lemma the_psalms_teacher_of_human_beings_supports_both_an_inference_to_divine_knowledge_and_a_distinct_inference_to_a_learner_being_moved:
  fixes god learner :: "'being"
    and teaches moves :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and knows :: "'being \<Rightarrow> bool"
  assumes "teaches god learner"
    "\<forall> a b. teaches a b \<longrightarrow> knows a"
    "\<forall> a b. teaches a b \<longrightarrow> moves a b"
  shows "knows god \<and> moves god learner"
  using assms by blast

lemma supplying_an_intellectual_power_and_imprinting_a_likeness_give_distinct_grounds_for_calling_god_a_mover_of_the_intellect:
  fixes god :: "'being"
    and pupil :: "'mind"
    and givesPower givesSpecies moves :: "'being \<Rightarrow> 'mind \<Rightarrow> bool"
  assumes "givesPower god pupil"
    "givesSpecies god pupil"
    "\<forall> a b. givesPower a b \<longrightarrow> moves a b"
    "\<forall> a b. givesSpecies a b \<longrightarrow> moves a b"
  shows "(givesPower god pupil \<and> givesSpecies god pupil) \<and> moves god pupil \<and> (\<forall> a b. givesPower a b \<or> givesSpecies a b \<longrightarrow> moves a b)"
  using giving_intellectual_power_and_species_moves_the_created_intellect[where god=god and mind=pupil and givesLight=givesPower and impressesSpecies=givesSpecies and movesIntellect=moves] assms by blast

lemma an_intelligible_ratio_derived_from_god_can_ground_an_act_of_knowing_in_a_mind_and_actual_subsistence_in_a_creature_without_identifying_the_two_recipients:
  fixes god mind thing :: "'being"
    and pattern :: "'ratio"
    and derives :: "'being \<Rightarrow> 'ratio \<Rightarrow> 'being \<Rightarrow> bool"
    and asKnown asExisting :: "'being \<Rightarrow> 'ratio \<Rightarrow> bool"
  assumes "derives god pattern mind \<and> derives god pattern thing"
    "asKnown mind pattern"
    "asExisting thing pattern"
    "mind \<noteq> thing"
  shows "(\<exists> g. derives g pattern mind \<and> derives g pattern thing) \<and> (asKnown mind pattern \<and> asExisting thing pattern) \<and> \<not> (\<forall> p q. asKnown p pattern \<longrightarrow> asExisting q pattern \<longrightarrow> p = q)"
  using assms by blast

lemma the_created_understanding_and_its_first_cause_can_each_account_for_the_same_immanent_act_at_a_different_level:
  fixes giver thinker :: "'being"
    and thought :: "'act"
    and immanent :: "'act \<Rightarrow> 'being \<Rightarrow> bool"
    and gives :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and primary secondary :: "'being \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "immanent thought thinker"
    "gives giver thinker"
    "\<forall> a b. immanent a b \<longrightarrow> secondary b a"
    "\<forall> g b a. gives g b \<longrightarrow> secondary b a \<longrightarrow> primary g a"
  shows "immanent thought thinker \<and> secondary thinker thought \<and> primary giver thought"
  using assms by blast

lemma sufficiency_of_the_light_and_the_likeness_together_is_compatible_with_both_being_received_from_a_first_principle:
  fixes learner :: "'mind"
    and light likeness knows received :: "'mind \<Rightarrow> bool"
  assumes "light learner \<and> likeness learner"
    "\<forall> m. light m \<longrightarrow> likeness m \<longrightarrow> knows m"
    "\<forall> m. light m \<longrightarrow> received m"
  shows "(knows learner \<and> received learner) \<and> \<not> (\<forall> m. knows m \<longrightarrow> \<not> received m)"
  using assms by blast

lemma an_impressed_created_likeness_can_actualize_an_intellect_without_being_a_medium_sufficient_to_see_the_divine_essence:
  fixes image :: "'spec"
    and created adequate finiteMode vision impressed :: "'spec \<Rightarrow> bool"
  assumes "created image \<and> impressed image"
    "\<forall> f. created f \<longrightarrow> finiteMode f"
    "\<forall> f. finiteMode f \<longrightarrow> \<not> adequate f"
    "\<forall> f. vision f \<longrightarrow> adequate f"
  shows "(impressed image \<and> \<not> vision image) \<and> \<not> (\<forall> f. impressed f \<longrightarrow> vision f)"
  using no_created_species_suffices_for_vision[where created=created and represents=adequate and finiteMode=finiteMode and visionsThrough=vision, OF assms(2,3,4)] assms(1) by blast

end
