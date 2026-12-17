theory The_Truth_That_Two_People_Can_Know
  imports Moral_Love_Effects
begin

lemma contention_with_a_rival_over_a_good_is_compatible_with_love_for_its_beneficiary:
  assumes "loves lover beneficiary" "contends lover rival" "\<And>p. contends lover p \<Longrightarrow> p = rival" "beneficiary \<noteq> rival"
  shows "loves lover beneficiary \<and> contends lover rival \<and> \<not> contends lover beneficiary \<and>
    \<not> (\<forall>p. contends lover p \<longrightarrow> \<not> loves lover beneficiary)"
  using assms by blast

lemma the_rivals_catching_up_can_end_preeminence_while_both_keep_the_truth_they_know:
  shows "\<exists>knows :: bool \<Rightarrow> bool \<Rightarrow> bool. \<exists>level :: bool \<Rightarrow> bool \<Rightarrow> nat.
    (\<forall>person time. knows person time) \<and> level True False < level False False \<and>
    \<not> level True True < level False True \<and> level False False = level False True \<and>
    level True False < level True True"
  by (rule exI[of _ "\<lambda>_ _ :: bool. True"], rule exI[of _ "\<lambda>person time. if person \<and> \<not> time then 0::nat else 1"]) simp

lemma zeal_for_the_same_good_can_include_correction_in_one_case_and_grief_in_another:
  fixes ardent :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool" and intended :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and harms :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and opposes can corrects bears grieves :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes love: "ardent lover g friend" and first: "harms one g" and second: "harms two g"
    and aim: "\<forall>x a y. ardent x a y \<longrightarrow> intended x a"
    and resist: "\<forall>x a e. intended x a \<longrightarrow> harms e a \<longrightarrow> opposes x e"
    and able: "can lover one" and unable: "\<not> can lover two"
    and action: "\<And>x e. opposes x e \<Longrightarrow> can x e \<Longrightarrow> corrects x e"
    and sorrow: "\<And>x e. opposes x e \<Longrightarrow> \<not> can x e \<Longrightarrow> bears x e \<and> grieves x e"
    and effect: "\<And>x e. corrects x e \<Longrightarrow> can x e"
  shows "corrects lover one \<and> ((bears lover two \<and> grieves lover two) \<and> \<not> corrects lover two) \<and> one \<noteq> two"
  using zeal_for_a_friend_resists_what_harms_them[where ardentlyWillsFor=ardent and movesStrongly=intended
    and harms=harms and resists=opposes and lover=lover and friend=friend and good=g and obstruction=one,
    OF love first aim resist]
    zeal_for_a_friend_resists_what_harms_them[where ardentlyWillsFor=ardent and movesStrongly=intended
    and harms=harms and resists=opposes and lover=lover and friend=friend and good=g and obstruction=two,
    OF love second aim resist] able unable action sorrow effect by blast

lemma hatred_of_an_impediment_has_its_explanation_in_the_good_to_which_it_is_opposed:
  assumes "loved g" "loved h" "impedes obstacle g" "\<not> impedes obstacle h"
    "\<And>e a. opposedFor e a \<longleftrightarrow> loved a \<and> impedes e a"
  shows "(opposedFor obstacle g \<and> \<not> opposedFor obstacle h) \<and> g \<noteq> h \<and> loved h"
  using assms by blast

lemma divine_zeal_that_stirs_another_to_love_admits_a_second_lover_of_the_same_good:
  assumes "loves god good" "creature \<noteq> god" "draws god creature good" "\<And>a b g. draws a b g \<Longrightarrow> loves b g"
  shows "(loves god good \<and> loves creature good) \<and> \<not> (\<forall>p. loves p good \<longrightarrow> p = god)"
  using assms by blast

end
