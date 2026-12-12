theory Anger_Repose_And_Difference_Of_Species
  imports Moral_Anger Two_Grounds_Of_Opposition
begin

lemma a_faculty_can_have_opposed_movements_even_though_one_passion_of_that_faculty_has_no_contrary:
  fixes fear daring anger :: "'passion"
    and within :: "'passion \<Rightarrow> bool"
    and opposed :: "'passion \<Rightarrow> 'passion \<Rightarrow> bool"
  assumes fearIn: "within fear"
    and daringIn: "within daring"
    and angerIn: "within anger"
    and pair: "opposed fear daring"
    and noAngerOpposite: "(\<forall> p. \<not> opposed anger p)"
  shows "((\<exists> a. (\<exists> b. within a \<and> within b \<and> opposed a b))) \<and> \<not> ((\<forall> a. within a \<longrightarrow> (\<exists> b. opposed a b)))"
proof
  show "\<exists>a b. within a \<and> within b \<and> opposed a b" by (intro exI[of _ fear] exI[of _ daring]; use fearIn daringIn pair in auto)
  show "\<not> (\<forall>a. within a \<longrightarrow> (\<exists>b. opposed a b))" using angerIn noAngerOpposite by blast
qed

lemma neither_flight_from_a_past_injury_nor_struggle_for_an_already_possessed_good_supplies_a_contrary_to_anger:
  fixes injury good :: "'thing"
    and settled obtained preventable stillArduous :: "'thing \<Rightarrow> bool"
    and oppositeByFlight oppositeByGood :: "'episode \<Rightarrow> bool"
  assumes already: "settled injury"
    and attained: "obtained good"
    and past: "(\<forall> x. settled x \<longrightarrow> \<not> preventable x)"
    and rest: "(\<forall> x. obtained x \<longrightarrow> \<not> stillArduous x)"
    and flight: "(\<forall> e. oppositeByFlight e \<longrightarrow> preventable injury)"
    and counterpart: "(\<forall> e. oppositeByGood e \<longrightarrow> stillArduous good)"
  shows "\<not> ((\<exists> e. oppositeByFlight e \<or> oppositeByGood e))"
using assms by blast

lemma sorrow_at_an_injury_can_persist_without_the_advance_against_it_characteristic_of_anger:
  fixes victim :: "'person"
    and injured sorrowful angry expectsRedress attacks :: "'person \<Rightarrow> bool"
  assumes wrong: "injured victim"
    and weighs: "(\<forall> x. injured x \<longrightarrow> sorrowful x)"
    and hope: "(\<forall> x. angry x \<longrightarrow> expectsRedress x)"
    and impossible: "\<not> expectsRedress victim"
    and inAnger: "(\<forall> x. attacks x \<longrightarrow> angry x)"
  shows "sorrowful victim \<and> \<not> attacks victim \<and> \<not> ((\<forall> x. injured x \<longrightarrow> angry x))"
proof -
  have caseOfSorrow: "sorrowful victim \<and> \<not> angry victim"
    by (rule anger_requires_grief_and_prospective_redress[where p=victim and injured=injured and sorrowful=sorrowful and angry=angry and expectsRedress=expectsRedress, OF wrong weighs hope impossible])
  show ?thesis using caseOfSorrow wrong inAnger by blast
qed

lemma calming_down_can_be_a_cessation_of_anger_without_the_arrival_of_a_contrary_passion:
  fixes before after :: "'stage"
    and anger :: "'passion"
    and present :: "'stage \<Rightarrow> 'passion \<Rightarrow> bool"
    and contrary :: "'passion \<Rightarrow> 'passion \<Rightarrow> bool"
  assumes onset: "present before anger"
    and quiet: "\<not> present after anger"
    and noSecond: "(\<forall> q. contrary anger q \<longrightarrow> \<not> present after q)"
  shows "before \<noteq> after \<and> \<not> ((\<exists> q. contrary anger q \<and> present after q)) \<and> \<not> ((present before anger \<and> \<not> present after anger) \<longrightarrow> (\<exists> q. contrary anger q \<and> present after q))"
using assms by blast

lemma one_good_can_be_loved_desired_and_enjoyed_in_three_different_relations:
  fixes love desire joy :: "'passion"
    and good :: "'object"
    and objectOf :: "'passion \<Rightarrow> 'object"
    and role :: "'passion \<Rightarrow> 'relation"
    and inclination motion repose :: "'relation"
    and leadsTo contrary :: "'passion \<Rightarrow> 'passion \<Rightarrow> bool"
  assumes common: "objectOf love = good \<and> objectOf desire = good \<and> objectOf joy = good"
    and acts: "role love = inclination \<and> role desire = motion \<and> role joy = repose"
    and stages: "inclination \<noteq> motion \<and> motion \<noteq> repose \<and> inclination \<noteq> repose"
    and cause: "leadsTo love joy"
    and compatible: "(\<forall> x y. leadsTo x y \<longrightarrow> \<not> contrary x y)"
  shows "(objectOf love = objectOf joy \<and> love \<noteq> joy \<and> \<not> contrary love joy) \<and> (love \<noteq> desire \<and> desire \<noteq> joy)"
using assms by metis

lemma equal_intensities_can_leave_inclination_motion_and_repose_formally_distinct:
  fixes desire joy :: "'passion"
    and good :: "'object"
    and objectOf :: "'passion \<Rightarrow> 'object"
    and degree :: "'passion \<Rightarrow> nat"
    and moves rests :: "'passion \<Rightarrow> bool"
  assumes sameObject: "objectOf desire = good \<and> objectOf joy = good"
    and sameIntensity: "degree desire = degree joy"
    and going: "moves desire"
    and arrived: "rests joy"
    and distinction: "(\<forall> p. rests p \<longrightarrow> \<not> moves p)"
  shows "desire \<noteq> joy \<and> \<not> ((\<forall> p q. objectOf p = objectOf q \<longrightarrow> degree p = degree q \<longrightarrow> p = q))"
using assms by metis

lemma the_six_and_five_lists_count_distinct_kinds_and_place_each_passion_on_one_side:
  "distinct concupiscible_kinds \<and> distinct irascible_kinds \<and>
   length concupiscible_kinds + length irascible_kinds = 11 \<and>
   (\<forall>p. p \<in> set concupiscible_kinds \<longleftrightarrow> p \<notin> set irascible_kinds)"
proof -
  have lists: "distinct concupiscible_kinds \<and> distinct irascible_kinds"
    by (simp add: concupiscible_kinds_def irascible_kinds_def)
  from eleven_kinds lists show ?thesis by auto
qed

end
