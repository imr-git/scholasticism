theory The_Names_Amor_And_Dilectio
  imports Moral_Love
begin

lemma the_same_good_can_be_loved_both_by_election_and_without_election:
  fixes rational animal :: "'a" and endOf :: "'a \<Rightarrow> 'g"
    and love choice dilection intellectual :: "'a \<Rightarrow> bool"
  assumes shared: "endOf animal = endOf rational" and intellect: "intellectual rational"
    and human: "love rational" and agree: "\<And>a. intellectual a \<Longrightarrow> (love a \<longleftrightarrow> dilection a)"
    and felt: "love animal" and brute: "\<not> choice animal"
    and elect: "\<forall>a. dilection a \<longrightarrow> choice a"
  shows "(dilection rational \<and> choice rational) \<and> (love animal \<and> \<not> dilection animal) \<and>
    endOf animal = endOf rational \<and> animal \<noteq> rational"
proof -
  have witness: "love animal \<and> \<not> dilection animal" by (rule dilection_requires_choice[where loves=love and chooses=choice and dilection=dilection and animal=animal, OF felt brute elect])
  from witness agree[OF intellect] human elect shared show ?thesis by auto
qed

datatype love_name = AmorName | DilectioName | CaritasName | AmicitiaName
datatype manner_of_naming = OccurrentName | HabitualName
fun love_signifies :: "love_name \<Rightarrow> manner_of_naming \<Rightarrow> bool" where
  "love_signifies CaritasName m = True"
| "love_signifies AmicitiaName m = (m = HabitualName)"
| "love_signifies AmorName m = (m = OccurrentName)"
| "love_signifies DilectioName m = (m = OccurrentName)"

lemma charity_can_name_both_an_act_and_a_habit_and_friendship_names_a_disposition:
  "(love_signifies n OccurrentName \<and> love_signifies n HabitualName \<longleftrightarrow> n = CaritasName) \<and>
   (love_signifies n HabitualName \<longleftrightarrow> n = CaritasName \<or> n = AmicitiaName) \<and>
   (love_signifies n OccurrentName \<longleftrightarrow> n \<noteq> AmicitiaName)"
  by (cases n) auto

lemma love_has_a_wider_extension_than_dilection_or_charity:
  fixes love choice prizes :: "'a \<Rightarrow> bool"
  assumes "love impulse" "\<not> choice impulse" "\<not> prizes impulse"
  defines "dilection \<equiv> \<lambda>a. love a \<and> choice a" and "charity \<equiv> \<lambda>a. love a \<and> prizes a"
  shows "(\<forall>a. dilection a \<or> charity a \<longrightarrow> love a) \<and> (\<exists>a. love a \<and> \<not> dilection a \<and> \<not> charity a)"
  unfolding dilection_def charity_def using assms(1-3) by blast

lemma neither_name_supplies_a_test_for_the_moral_quality_of_an_act_of_will:
  fixes love dilection upright :: "'a \<Rightarrow> bool"
  assumes "upright right" "\<not> upright perverse" "love right \<and> dilection right" "love perverse \<and> dilection perverse"
  shows "(\<not> (\<forall>a. dilection a \<longrightarrow> upright a) \<and> \<not> (\<forall>a. love a \<longrightarrow> \<not> upright a)) \<and>
    (right \<noteq> perverse \<and> love perverse \<and> dilection right)"
  using assms by blast

lemma divine_attraction_can_extend_the_reach_of_love_beyond_unaided_judgment:
  fixes unaided draws reachesByLove :: "'a \<Rightarrow> bool"
  assumes "\<And>a. draws a \<Longrightarrow> reachesByLove a" "\<exists>a. draws a \<and> \<not> unaided a"
  shows "(\<exists>a. reachesByLove a \<and> \<not> unaided a) \<and> \<not> (\<forall>a. reachesByLove a \<longrightarrow> unaided a)"
  using assms by blast

end
