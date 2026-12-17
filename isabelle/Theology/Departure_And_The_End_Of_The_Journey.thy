theory Departure_And_The_End_Of_The_Journey
  imports Moral_Hatred
begin

lemma two_numbers_of_the_same_kind_can_stand_in_an_asymmetric_construction_order:
  shows "\<exists>(first :: nat) (second :: nat). (0 < first \<and> 0 < second) \<and> second = Suc first \<and> \<not> (\<exists>k. first = second + Suc k)"
  by (rule exI[of _ "2::nat"], rule exI[of _ "3::nat"]) auto

lemma contrary_affects_of_the_same_object_are_compatible_with_loving_a_good_and_hating_its_obstacle:
  fixes hates loves fitting :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and impedes :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes repels: "\<forall>x y. hates x y \<longrightarrow> (\<exists>z. impedes y z \<and> fitting x z)"
    and affection: "\<forall>x z. fitting x z \<longrightarrow> loves x z" and hatred: "hates p obstacle"
    and sameRespect: "\<And>x y. loves x y \<Longrightarrow> \<not> hates x y"
  shows "\<not> loves p obstacle \<and> (\<exists>g. loves p g \<and> \<not> hates p g \<and> impedes obstacle g \<and> g \<noteq> obstacle)"
  using hatred_presupposes_a_loved_good[where hates=hates and loves=loves and fitting=fitting and
    obstructs=impedes and p=p and bad=obstacle, OF repels affection hatred] sameRespect hatred by blast

lemma leaving_one_terminus_first_in_execution_does_not_make_it_first_in_intention:
  fixes time :: "'e \<Rightarrow> nat"
  assumes "time leave < time arrive" "forSakeOf leave arrive" "\<And>a b. forSakeOf a b \<Longrightarrow> \<not> forSakeOf b a"
  shows "(time leave < time arrive \<and> forSakeOf leave arrive) \<and>
    \<not> (\<forall>a b. time a < time b \<longrightarrow> forSakeOf b a) \<and> leave \<noteq> arrive"
  using assms by auto

lemma augustines_four_named_affections_require_a_general_premise_to_extend_the_conclusion_to_hatred:
  shows "(\<exists>fromLove :: nat \<Rightarrow> bool. (\<forall>i<5. i < 4 \<longrightarrow> fromLove i) \<and> \<not> fromLove 4) \<and>
    (\<forall>(affection :: nat \<Rightarrow> bool) (fromLove :: nat \<Rightarrow> bool).
       (\<forall>i<5. affection i \<longrightarrow> fromLove i) \<longrightarrow> affection 4 \<longrightarrow> fromLove 4)"
  by (intro conjI, rule exI[of _ "\<lambda>i::nat. i < 4"]) auto

end
