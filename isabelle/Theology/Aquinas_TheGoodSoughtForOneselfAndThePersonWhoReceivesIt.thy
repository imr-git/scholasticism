theory Aquinas_TheGoodSoughtForOneselfAndThePersonWhoReceivesIt
  imports Aquinas_LoveOfTheEndAndChoiceOfGoodsForItsSake The_Good_Willed_And_Its_Beneficiary
begin

lemma the_same_good_cannot_be_end_and_means_in_the_same_respect_under_the_objectors_exclusivity_premise:
  fixes self :: "'person"
    and respect :: "'kind"
    and asEnd asMeans :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "asEnd self respect"
    "\<forall> x r. asEnd x r \<longrightarrow> \<not> asMeans x r"
  shows "\<not> asMeans self respect \<and> \<not> (asEnd self respect \<and> asMeans self respect)"
  using assms by blast

lemma a_relation_defined_as_joining_previously_distinct_subjects_cannot_relate_a_subject_to_itself:
  fixes loves joins :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> a b. loves a b \<longrightarrow> joins a b"
    "\<forall> a b. joins a b \<longrightarrow> a \<noteq> b"
  shows "\<forall> x. \<not> loves x x"
  using assms by blast

lemma treating_every_movement_of_love_as_a_transition_to_another_subject_would_rule_out_both_claimed_modes_of_self_love:
  fixes natural elective towardAnother :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> a b. natural a b \<or> elective a b \<longrightarrow> towardAnother a b"
    "\<forall> a b. towardAnother a b \<longrightarrow> a \<noteq> b"
  shows "\<forall> x. \<not> natural x x \<and> \<not> elective x x"
  using assms by blast

lemma taking_one_own_good_as_a_pattern_for_friendship_requires_the_self_directed_relation_that_an_unrestricted_prohibition_denies:
  fixes agent friend :: "'person"
    and goodwill :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "goodwill agent friend"
    "\<forall> a b. goodwill a b \<longrightarrow> goodwill a a"
  shows "goodwill agent agent \<and> \<not> (\<forall> p. \<not> goodwill p p)"
  using assms by blast

lemma wanting_knowledge_for_oneself_preserves_the_distinction_between_a_subsistent_recipient_and_the_good_desired_for_that_recipient:
  fixes learner :: "'person"
    and knowledge :: "'kind"
    and wills :: "'person \<Rightarrow> 'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and asGood :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and forWhom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "wills learner knowledge learner"
    "\<forall> a g b. wills a g b \<longrightarrow> asGood a g"
    "\<forall> a g b. wills a g b \<longrightarrow> forWhom a b"
  shows "(asGood learner knowledge \<and> forWhom learner learner) \<and> (\<exists> g. wills learner g learner)"
  using willing_something_good_for_oneself_still_has_both_termini[where wills=wills and asGood=asGood and forWhom=forWhom and lover=learner and gift=knowledge] assms by blast

lemma natural_self_love_and_elective_self_love_can_concern_two_different_goods_desired_for_the_same_angel:
  fixes angel :: "'person"
    and perfection chosenGift :: "'kind"
    and natural elected goodFor :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and wants :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "natural perfection angel"
    "elected chosenGift angel \<and> \<not> natural chosenGift angel"
    "\<forall> g. natural g angel \<longrightarrow> wants angel g \<and> goodFor g angel"
    "\<forall> g. elected g angel \<longrightarrow> wants angel g \<and> goodFor g angel"
  shows "(wants angel perfection \<and> goodFor perfection angel) \<and> (wants angel chosenGift \<and> goodFor chosenGift angel) \<and> perfection \<noteq> chosenGift"
  using self_love_in_natural_and_chosen_goods[where a=angel and natural=natural and chosen=elected and goodFor=goodFor and wants=wants] assms by metis

lemma the_identity_of_the_beneficiary_does_not_make_the_natural_and_chosen_gifts_the_same_good:
  fixes self :: "'person"
    and endAct meansAct :: "'kind"
    and recipient :: "'kind \<Rightarrow> 'person"
    and gift :: "'kind \<Rightarrow> 'kind"
  assumes "recipient endAct = self \<and> recipient meansAct = self"
    "gift endAct \<noteq> gift meansAct"
  shows "recipient endAct = recipient meansAct \<and> endAct \<noteq> meansAct \<and> \<not> (\<forall> a b. recipient a = recipient b \<longrightarrow> gift a = gift b)"
  using assms by metis

lemma self_unity_can_ground_a_union_with_someone_else_without_self_unity_itself_being_an_acquired_union:
  fixes lover friend :: "'person"
    and united :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "united lover friend"
    "\<forall> a b. united a b \<longrightarrow> a \<noteq> b"
  shows "lover \<noteq> friend \<and> \<not> united lover lover \<and> (\<exists> other. united lover other)"
  using assms by blast

lemma an_immanent_act_may_return_to_its_own_subject_without_requiring_two_subjects_of_the_act:
  fixes self :: "'person"
    and gift :: "'kind"
    and ownForm :: "'person \<Rightarrow> 'kind"
    and intelligible present knowsThrough :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and willsFor :: "'person \<Rightarrow> 'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and love :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "intelligible (ownForm self) self"
    "present (ownForm self) self"
    "\<forall> f a. intelligible f a \<longrightarrow> present f a \<longrightarrow> knowsThrough f a"
    "willsFor self gift self"
    "\<forall> a g b. willsFor a g b \<longrightarrow> love a b"
  shows "knowsThrough (ownForm self) self \<and> love self self \<and> \<not> (\<forall> a b. love a b \<longrightarrow> a \<noteq> b)"
  using an_immaterial_subsistent_form_knows_itself[where angel=self and ownForm=ownForm and actuallyIntelligible=intelligible and presentIn=present and knowsThrough=knowsThrough] assms by blast

end
