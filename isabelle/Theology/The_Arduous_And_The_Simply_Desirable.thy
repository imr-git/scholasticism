theory The_Arduous_And_The_Simply_Desirable
  imports Moral_Passions Aquinas_RationalChoice Aquinas_VitalPowers
begin

lemma overcoming_an_obstacle_can_issue_in_joy_without_making_the_struggle_an_act_of_the_same_power:
  fixes obstacle food :: "'thing"
    and irascible concupiscible :: "'power"
    and struggle repose :: "'episode"
    and blocks :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and seeks removes :: "'power \<Rightarrow> 'thing \<Rightarrow> bool"
    and defends :: "'power \<Rightarrow> 'power \<Rightarrow> bool"
    and follows :: "'episode \<Rightarrow> 'episode \<Rightarrow> bool"
    and faculty :: "'episode \<Rightarrow> 'power"
  assumes hindrance: "blocks obstacle food"
    and inclination: "seeks concupiscible food"
    and combat: "removes irascible obstacle"
    and service: "(\<forall> x y p q. blocks x y \<longrightarrow> seeks p y \<longrightarrow> removes q x \<longrightarrow> defends q p)"
    and result: "follows repose struggle"
    and initial: "faculty struggle = irascible"
    and finalAct: "faculty repose = concupiscible"
    and different: "irascible \<noteq> concupiscible"
  shows "defends irascible concupiscible \<and> \<not> ((\<forall> e f. follows f e \<longrightarrow> faculty e = faculty f))"
proof -
  have protective: "defends irascible concupiscible"
    by (rule removing_an_obstacle_serves_the_concupiscible_end[where obstacle=obstacle and food=food and irascible=irascible and concupiscible=concupiscible and blocks=blocks and seeks=seeks and removes=removes and defends=defends, OF hindrance inclination combat service])
  show ?thesis using protective result initial finalAct different by metis
qed

lemma hatred_of_a_vice_can_motivate_opposition_to_it_without_becoming_that_act_of_opposition:
  fixes hatred opposition :: "'episode"
    and vice :: "'object"
    and hates fights :: "'episode \<Rightarrow> 'object \<Rightarrow> bool"
    and concupiscible irascible :: "'episode \<Rightarrow> bool"
    and motivates :: "'episode \<Rightarrow> 'episode \<Rightarrow> bool"
  assumes aversion: "hates hatred vice"
    and combat: "fights opposition vice"
    and link: "motivates hatred opposition"
    and properHatred: "(\<forall> e x. hates e x \<longrightarrow> concupiscible e)"
    and properCombat: "(\<forall> e x. fights e x \<longrightarrow> irascible e)"
    and division: "(\<forall> e. concupiscible e \<longrightarrow> \<not> irascible e)"
  shows "concupiscible hatred \<and> irascible opposition \<and> hatred \<noteq> opposition \<and> \<not> ((\<forall> a b. motivates a b \<longrightarrow> irascible b \<longrightarrow> irascible a))"
using assms by blast

lemma two_powers_can_refer_to_the_same_good_under_aspects_that_distinguish_their_acts:
  fixes simple arduous :: "'power"
    and pleasant difficult :: "'aspect"
    and food :: "'thing"
    and formalObject :: "'power \<Rightarrow> 'aspect"
    and concerns :: "'power \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes first: "formalObject simple = pleasant"
    and second: "formalObject arduous = difficult"
    and aspects: "pleasant \<noteq> difficult"
    and oneGood: "concerns simple food \<and> concerns arduous food"
  shows "simple \<noteq> arduous \<and> ((\<exists> g. concerns simple g \<and> concerns arduous g)) \<and> \<not> ((\<forall> x y g. concerns x g \<longrightarrow> concerns y g \<longrightarrow> x = y))"
proof -
  have distinct: "simple \<noteq> arduous"
    by (rule formal_objects_distinguish_sight_and_hearing[where sight=simple and hearing=arduous and color=pleasant and sound=difficult and formalObject=formalObject, OF first second aspects])
  show ?thesis using distinct oneGood by blast
qed

lemma a_difference_of_power_divides_genera_while_acts_of_the_same_power_can_still_differ_in_species:
  fixes love desire hope :: "'episode"
    and faculty :: "'episode \<Rightarrow> 'power"
    and species :: "'episode \<Rightarrow> 'species"
    and genus :: "'species \<Rightarrow> 'genus"
    and order :: "'power \<Rightarrow> 'genus"
  assumes division: "(\<forall> a. genus (species a) = order (faculty a))"
    and separation: "(\<forall> p q. order p = order q \<longrightarrow> p = q)"
    and one: "faculty love = faculty desire"
    and two: "faculty desire \<noteq> faculty hope"
    and specified: "species love \<noteq> species desire"
  shows "genus (species love) = genus (species desire) \<and> genus (species desire) \<noteq> genus (species hope) \<and> species desire \<noteq> species hope \<and> \<not> ((\<forall> x y. faculty x = faculty y \<longrightarrow> species x = species y))"
using assms by metis

lemma a_threefold_parable_can_admit_a_moral_reading_without_uniquely_fixing_a_division_of_powers:
  fixes moral trinitarian :: "'reading"
    and measures :: "'sign"
    and applies :: "'reading \<Rightarrow> 'sign \<Rightarrow> bool"
    and concernsPowers :: "'reading \<Rightarrow> bool"
  assumes moralReading: "applies moral measures"
    and otherReading: "applies trinitarian measures"
    and faculties: "concernsPowers moral"
    and otherSubject: "\<not> concernsPowers trinitarian"
  shows "((\<exists> r. applies r measures \<and> concernsPowers r)) \<and> moral \<noteq> trinitarian \<and> \<not> ((\<forall> r. applies r measures \<longrightarrow> concernsPowers r)) \<and> \<not> ((\<forall> r. applies r measures \<longrightarrow> r = moral))"
using assms by blast

end
