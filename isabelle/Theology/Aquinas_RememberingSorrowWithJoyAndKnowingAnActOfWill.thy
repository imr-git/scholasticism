theory Aquinas_RememberingSorrowWithJoyAndKnowingAnActOfWill
  imports Aquinas_ThinkingOfAStoneAndThinkingThatOneThinksOfIt
begin

lemma distinct_powers_can_have_one_bearer_leaving_open_the_intellectual_presence_of_an_act_of_will:
  fixes will intellect :: "'faculty"
    and self :: "'mind"
    and bearer :: "'faculty \<Rightarrow> 'mind"
  assumes "will \<noteq> intellect"
    "bearer will = self"
    "bearer intellect = self"
  shows "(\<exists> f g. f \<noteq> g \<and> bearer f = bearer g) \<and> \<not> (\<forall> f g. f \<noteq> g \<longrightarrow> bearer f \<noteq> bearer g)"
  proof -
  note h = distinct_faculties_can_belong_to_one_mind[where memory=will and understanding=intellect and self=self and bearer=bearer, OF assms]
  show ?thesis using h assms by blast
qed

lemma different_formal_objects_can_apply_to_the_same_thing_as_understood_and_as_desirable:
  fixes endGood :: "'thing"
    and knownAsTrue desiredAsGood :: "'thing \<Rightarrow> bool"
  assumes "knownAsTrue endGood \<and> desiredAsGood endGood"
  shows "(\<exists> x. knownAsTrue x \<and> desiredAsGood x) \<and> \<not> (\<forall> x. knownAsTrue x \<longrightarrow> \<not> desiredAsGood x)"
  using assms by blast

lemma a_joyful_remembrance_of_an_earlier_sorrow_need_not_reproduce_the_original_affection:
  fixes before now :: "'time"
    and sad glad remembersSorrow :: "'time \<Rightarrow> bool"
  assumes "sad before"
    "glad now \<and> remembersSorrow now"
    "\<forall> t. glad t \<longrightarrow> \<not> sad t"
  shows "(remembersSorrow now \<and> \<not> sad now) \<and> before \<noteq> now \<and> \<not> (\<forall> t. remembersSorrow t \<longrightarrow> sad t)"
  using assms by blast

lemma understanding_that_one_wills_something_gives_an_intellectual_object_distinct_from_the_thing_willed:
  fixes endGood volition :: "'item"
    and wants knows :: "'item \<Rightarrow> bool"
    and isActToward :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "wants endGood \<and> isActToward volition endGood"
    "knows volition"
    "volition \<noteq> endGood"
  shows "(\<exists> a g. knows a \<and> wants g \<and> isActToward a g \<and> a \<noteq> g) \<and> \<not> (\<forall> a g. knows a \<longrightarrow> isActToward a g \<longrightarrow> a = g)"
  using assms by blast

lemma the_inclination_following_an_understood_good_can_itself_be_known_by_the_intellectual_subject:
  fixes mind :: "'mind"
    and choice :: "'act"
    and followsReason intelligiblyPresent apprehends :: "'mind \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "followsReason mind choice"
    "\<forall> s a. followsReason s a \<longrightarrow> intelligiblyPresent s a"
    "\<forall> s a. intelligiblyPresent s a \<longrightarrow> apprehends s a"
  shows "(apprehends mind choice \<and> intelligiblyPresent mind choice) \<and> (\<exists> a. followsReason mind a \<and> apprehends mind a)"
  proof -
  note h = a_rational_inclination_is_intelligible_to_its_subject[where mind=mind and volition=choice and consequentOnIntellect=followsReason and intelligiblyPresent=intelligiblyPresent and apprehends=apprehends, OF assms]
  show ?thesis using h assms(1,2) by blast
qed

lemma recognizing_that_one_now_wills_and_knowing_the_nature_of_willing_have_different_requirements:
  fixes immediate studied :: "'stage"
    and perceivesVolition explainsVolition understandsPrinciple :: "'stage \<Rightarrow> bool"
  assumes "perceivesVolition immediate \<and> \<not> explainsVolition immediate"
    "explainsVolition studied"
    "\<forall> s. explainsVolition s \<longrightarrow> understandsPrinciple s"
  shows "(perceivesVolition immediate \<and> understandsPrinciple studied) \<and> immediate \<noteq> studied \<and> \<not> (\<forall> s. perceivesVolition s \<longrightarrow> explainsVolition s)"
  using assms by blast

lemma the_same_person_can_know_an_act_of_one_faculty_by_another_when_the_act_has_an_intelligible_principle_in_that_person:
  fixes will intellect :: "'faculty"
    and soul :: "'mind"
    and act :: "'act"
    and bearer :: "'faculty \<Rightarrow> 'mind"
    and inPower :: "'act \<Rightarrow> 'faculty \<Rightarrow> bool"
    and intelligibleOrigin knows :: "'mind \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "bearer will = soul \<and> bearer intellect = soul"
    "inPower act will"
    "intelligibleOrigin soul act"
    "\<forall> x f a. bearer f = x \<longrightarrow> inPower a f \<longrightarrow> intelligibleOrigin x a \<longrightarrow> knows x a"
  shows "(knows (bearer intellect) act \<and> inPower act will) \<and> bearer intellect = bearer will"
  using assms by metis

lemma understanding_a_good_and_desiring_a_truth_defeat_a_division_of_their_objects_into_disjoint_classes:
  fixes truth good :: "'respect"
    and knowable desirable :: "'respect \<Rightarrow> bool"
    and understands longsFor :: "'respect \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes "knowable good"
    "desirable truth"
    "\<forall> k. knowable k \<longrightarrow> understands truth k"
    "\<forall> k. desirable k \<longrightarrow> longsFor good k"
  shows "(understands truth good \<and> longsFor good truth) \<and> \<not> (\<forall> r. knowable r \<longrightarrow> \<not> understands truth r)"
  proof -
  note h = the_good_can_be_known_as_true_and_truth_itself_can_be_desired_as_the_intellects_good[where truth=truth and good=good and knowable=knowable and desirable=desirable and understands=understands and longsFor=longsFor, OF assms]
  show ?thesis using h assms(1) by blast
qed

lemma an_affection_known_in_its_intellectual_principle_need_be_neither_a_bodily_image_nor_an_art_inhering_in_its_subject:
  fixes affection good :: "'item"
    and follows :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and conceived knownByOrigin imageOfBody residentArt :: "'item \<Rightarrow> bool"
  assumes "follows affection good \<and> conceived good"
    "\<forall> a g. follows a g \<longrightarrow> conceived g \<longrightarrow> knownByOrigin a"
    "\<not> imageOfBody affection \<and> \<not> residentArt affection"
  shows "knownByOrigin affection \<and> \<not> (\<forall> a. knownByOrigin a \<longrightarrow> imageOfBody a \<or> residentArt a)"
  using assms by blast

end
