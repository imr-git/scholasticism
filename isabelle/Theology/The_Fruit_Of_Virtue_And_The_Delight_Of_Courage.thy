theory The_Fruit_Of_Virtue_And_The_Delight_Of_Courage
  imports Enjoyment_And_Its_End Moral_Fruits The_End_Of_Courage_Its_Delight_And_The_Evidence_Of_Habit_Disputed
begin

lemma the_effect_of_the_spirit_can_also_be_desirable_in_itself_while_both_readings_allow_a_further_end:
  fixes act beatitude :: "'good"
    and produced fruit sought loved ultimate :: "'good \<Rightarrow> bool"
    and forEnd :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes effect: "produced act"
    and pauline: "\<forall>x. produced x \<longrightarrow> fruit x"
    and gloss: "\<forall>x. fruit x \<longrightarrow> sought x"
    and affection: "\<forall>x. sought x \<longrightarrow> loved x"
    and harvest: "\<forall>x. fruit x \<longrightarrow> forEnd x beatitude"
    and different: "beatitude \<noteq> act"
    and finalRest: "\<forall>x y. ultimate x \<longrightarrow> forEnd x y \<longrightarrow> y = x"
  shows "(produced act \<and> fruit act \<and> \<not> (\<forall>x. fruit x \<longrightarrow> ultimate x)) \<and> ((sought act \<and> loved act) \<and> forEnd act beatitude \<and> \<not> (\<forall>x. loved x \<longrightarrow> ultimate x))"
proof -
 have named: "fruit act" using effect pauline by blast
 note intrinsic = the_fruit_can_be_sought_for_its_own_worth_and_still_direct_the_seeker_to_the_inheritance_for_which_it_bears_fruit[OF named gloss affection harvest different finalRest]
 have beyond: "forEnd act beatitude" using intrinsic by blast
 note relative = the_fruit_of_the_spirit_can_be_loved_intrinsically_and_still_be_ordered_to_beatitude[OF effect pauline gloss affection beyond different finalRest]
 show ?thesis using effect relative intrinsic by blast
qed

lemma spiritual_fruit_and_sweet_medicine_exemplify_a_formal_ground_of_delight_distinct_from_the_final_good_sought:
  fixes possessor :: "'person"
    and act beatitude health sweet bitter :: "'good"
    and has delights :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and loved ultimate produced fitting complete fruit pleasant remedy patientEnd :: "'good \<Rightarrow> bool"
    and forEnd :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes possession: "has possessor act"
    and holyJoy: "\<forall>p. has p act \<longrightarrow> delights p act"
    and intrinsic: "\<forall>x. delights possessor x \<longrightarrow> loved x"
    and onward: "forEnd act beatitude"
    and different: "beatitude \<noteq> act"
    and finalRest: "\<forall>x y. ultimate x \<longrightarrow> forEnd x y \<longrightarrow> y = x"
    and operation: "produced act \<and> fitting act \<and> complete act"
    and fittingJoy: "\<forall>x. fitting x \<longrightarrow> delights possessor x"
    and metaphor: "\<forall>x. produced x \<longrightarrow> complete x \<longrightarrow> delights possessor x \<longrightarrow> fruit x"
    and recovery: "patientEnd health"
    and medicines: "remedy sweet \<and> remedy bitter"
    and flavors: "pleasant sweet \<and> \<not> pleasant bitter"
    and treatment: "\<forall>x. remedy x \<longrightarrow> forEnd x health \<and> \<not> patientEnd x"
  shows "(fruit act \<and> delights possessor act \<and> \<not> ultimate act) \<and> (patientEnd health \<and> (pleasant sweet \<and> forEnd sweet health \<and> \<not> patientEnd sweet) \<and> (\<not> pleasant bitter \<and> forEnd bitter health))"
proof -
 note spiritual = the_spiritual_delight_a_virtue_gives_its_possessor_does_not_make_the_virtue_the_last_end_of_the_delight[where possessor=possessor and virtue=act and beatitude=beatitude and has=has and delights=delights and loved=loved and ultimate=ultimate and forEnd=forEnd, OF possession holyJoy intrinsic onward different finalRest]
 note fruitOfOperation = a_spiritual_fruit_is_an_operation_of_its_principle[where producedBySpirit=produced and fitting=fitting and delightful="delights possessor" and finalAct=complete and fruit=fruit and a=act, OF operation fittingJoy metaphor]
 show ?thesis using spiritual fruitOfOperation recovery medicines flavors treatment by blast
qed

lemma the_augustinian_objection_directs_the_courageous_act_to_beatitude_while_its_expression_of_the_habit_can_be_a_nearer_end:
  fixes agent :: "'person"
    and courage beatitude :: "'good"
    and deed :: "'act"
    and loves :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and indifferent wantsHappinessToLast wantsLifeToLast :: "'person \<Rightarrow> bool"
    and virtue forBeatitude refers :: "'good \<Rightarrow> bool"
    and exercises nearer directed :: "'act \<Rightarrow> 'good \<Rightarrow> bool"
  assumes actual: "loves agent courage"
    and forTheEnd: "\<forall>p. loves p courage \<longrightarrow> loves p beatitude"
    and loss: "\<forall>p. indifferent p \<longrightarrow> \<not> loves p beatitude"
    and hold: "\<forall>p. loves p beatitude \<longrightarrow> wantsHappinessToLast p"
    and life: "\<forall>p. wantsHappinessToLast p \<longrightarrow> wantsLifeToLast p"
    and moral: "virtue courage"
    and augustine: "\<forall>v. virtue v \<longrightarrow> forBeatitude v"
    and finalOrder: "\<forall>v. forBeatitude v \<longrightarrow> refers v"
    and expresses: "exercises deed courage"
    and proximate: "\<forall>d v. exercises d v \<longrightarrow> nearer d v"
    and ordersAct: "\<forall>d v. exercises d v \<longrightarrow> refers v \<longrightarrow> directed d beatitude"
    and different: "courage \<noteq> beatitude"
  shows "(loves agent beatitude \<and> \<not> indifferent agent \<and> wantsLifeToLast agent) \<and> (nearer deed courage \<and> directed deed beatitude \<and> \<not> (\<forall>x y. nearer deed x \<longrightarrow> directed deed y \<longrightarrow> x = y))"
proof -
 note survival = augustines_love_of_beatitude_excludes_indifference_to_its_loss_and_explains_why_the_virtues_cannot_counsel_that_indifference[OF actual forTheEnd loss hold life]
 note finalOrderOfCourage = augustines_ordering_of_the_virtues_to_happiness_denies_that_the_habit_alone_is_the_final_end[OF moral augustine finalOrder]
 have near: "nearer deed courage" and distant: "directed deed beatitude" using expresses proximate ordersAct finalOrderOfCourage by blast+
 show ?thesis using survival near distant different by blast
qed

lemma delight_in_the_good_of_a_courageous_act_can_refresh_the_mind_of_the_agent_whose_body_is_suffering:
  fixes agent :: "'person"
    and deed beatitude :: "'good"
    and has delights :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and virtuous fruit refreshes wounded comfortable loved ultimate :: "'good \<Rightarrow> bool"
    and forEnd :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes possession: "has agent deed"
    and holyJoy: "\<forall>p. has p deed \<longrightarrow> delights p deed"
    and intrinsic: "\<forall>x. delights agent x \<longrightarrow> loved x"
    and onward: "forEnd deed beatitude"
    and different: "beatitude \<noteq> deed"
    and finalRest: "\<forall>x y. ultimate x \<longrightarrow> forEnd x y \<longrightarrow> y = x"
    and courage: "virtuous deed"
    and gloss: "\<forall>a. virtuous a \<longrightarrow> fruit a"
    and refreshment: "\<forall>a. fruit a \<longrightarrow> refreshes a"
    and injury: "wounded deed"
    and felt: "\<forall>a. wounded a \<longrightarrow> \<not> comfortable a"
  shows "(refreshes deed \<and> delights agent deed \<and> \<not> ultimate deed) \<and> (wounded deed \<and> \<not> comfortable deed \<and> \<not> (\<forall>a. refreshes a \<longrightarrow> comfortable a))"
proof -
 note principalGood = the_spiritual_delight_a_virtue_gives_its_possessor_does_not_make_the_virtue_the_last_end_of_the_delight[where possessor=agent and virtue=deed and beatitude=beatitude and has=has and delights=delights and loved=loved and ultimate=ultimate and forEnd=forEnd, OF possession holyJoy intrinsic onward different finalRest]
 note refreshesMind = ambroses_reading_of_the_fruit_of_the_spirit_locates_the_pleasure_in_the_mind[OF courage gloss refreshment]
 show ?thesis using principalGood refreshesMind injury felt by blast
qed

end
