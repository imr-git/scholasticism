theory The_Gift_Of_Union_And_The_Habit_Of_Grace
  imports Personal_Union Moral_Essence_Of_Grace
begin

lemma grace_as_the_free_divine_will_reaches_a_good_beyond_the_power_of_its_recipient:
  fixes christ :: "'recipient"
    and speciallyLoved freelyWilled receivesGood canProcure :: "'recipient \<Rightarrow> bool"
  assumes favor: "speciallyLoved christ"
    and will: "(\<forall> r. speciallyLoved r \<longrightarrow> freelyWilled r)"
    and effect: "(\<forall> r. freelyWilled r \<longrightarrow> receivesGood r)"
    and excess: "\<not> canProcure christ"
  shows "receivesGood christ \<and> \<not> ((\<forall> r. receivesGood r \<longrightarrow> canProcure r))"
proof -
  have gift: "receivesGood christ"
    by (rule divine_love_produces_a_good_in_the_recipient[where speciallyLoved=speciallyLoved and willsEternalGood=freelyWilled, OF favor will effect])
  show ?thesis by (rule conjI[OF gift]) (use excess gift in blast)
qed

lemma a_participated_likeness_and_union_to_the_divine_person_are_distinct_gifts:
  fixes habit union :: "'gift"
    and likeness accidental personal gratuitous :: "'gift \<Rightarrow> bool"
  assumes quality: "likeness habit \<and> accidental habit"
    and united: "personal union \<and> \<not> accidental union"
    and free: "gratuitous habit \<and> gratuitous union"
  shows "habit \<noteq> union \<and> gratuitous union \<and> \<not> ((\<forall> g. gratuitous g \<longrightarrow> accidental g))"
using assms by metis

lemma pauls_bodily_indwelling_reaches_both_constituents_without_extending_a_habit_to_the_body:
  fixes soul body :: "'constituent"
    and constituent united quality :: "'constituent \<Rightarrow> bool"
  assumes whole: "(\<forall> c. constituent c \<longrightarrow> united c)"
    and parts: "constituent soul \<and> constituent body"
    and habit: "quality soul"
    and seat: "(\<forall> c. quality c \<longrightarrow> c = soul)"
    and different: "body \<noteq> soul"
  shows "(united soul \<and> united body) \<and> quality soul \<and> \<not> quality body"
using assms by blast

lemma the_body_in_colossians_can_designate_fulfillment_in_contrast_with_a_shadow:
  fixes rite christ :: "'case"
    and foretells fulfilled bodilyInThisReading :: "'case \<Rightarrow> bool"
  assumes shadow: "foretells rite \<and> \<not> fulfilled rite"
    and reality: "fulfilled christ"
    and gloss: "(\<forall> c. bodilyInThisReading c \<longleftrightarrow> fulfilled c)"
  shows "bodilyInThisReading christ \<and> \<not> bodilyInThisReading rite \<and> rite \<noteq> christ"
using assms by metis

lemma the_three_modes_of_presence_distinguish_creatures_saints_and_the_incarnate_son:
  fixes creature saint christ :: "'subject"
    and ordinary sanctified personal :: "'subject \<Rightarrow> bool"
  assumes ordinaryCase: "ordinary creature \<and> \<not> sanctified creature"
    and holy: "ordinary saint \<and> sanctified saint \<and> \<not> personal saint"
    and incarnate: "ordinary christ \<and> sanctified christ \<and> personal christ"
  shows "(\<not> ((\<forall> x. ordinary x \<longrightarrow> sanctified x)) \<and> \<not> ((\<forall> x. sanctified x \<longrightarrow> personal x))) \<and> personal christ"
using assms by blast

lemma the_same_gratuitous_beginning_can_ground_different_kinds_of_union:
  "\<exists>(gift :: bool \<Rightarrow> bool) habit. gift False \<and> gift True \<and> habit False \<and> \<not> habit True"
  using gratis_does_not_entail_habitually_mediated by fast

end
