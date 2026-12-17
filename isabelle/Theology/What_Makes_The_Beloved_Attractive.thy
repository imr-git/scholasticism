theory What_Makes_The_Beloved_Attractive
  imports Moral_Love_Causes Moral_Objects
begin

lemma a_gain_sought_through_injustice_can_explain_a_choice_that_remains_evil:
  fixes chooses seemsSuitable appearsGood :: "'p \<Rightarrow> 'a \<Rightarrow> bool" and reallyGood :: "'a \<Rightarrow> bool"
    and secures :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and wants :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes motive: "secures wrong gain \<and> wants lover gain"
    and choice: "chooses lover wrong" and evil: "\<not> reallyGood wrong"
    and suitable: "\<forall>p a. chooses p a \<longrightarrow> seemsSuitable p a"
    and good: "\<forall>p a. seemsSuitable p a \<longrightarrow> appearsGood p a"
  shows "(\<exists>g. secures wrong g \<and> wants lover g) \<and> (appearsGood lover wrong \<and> \<not> reallyGood wrong)
    \<and> \<not> (\<forall>p a. chooses p a \<longrightarrow> reallyGood a)"
proof -
  have aspect: "appearsGood lover wrong \<and> \<not> reallyGood wrong"
    by (rule apparent_good_as_object[where wills=chooses and appearsSuitable=seemsSuitable and
       appearsGood=appearsGood and reallyGood=reallyGood and p=lover and g=wrong, OF suitable good choice evil])
  with motive choice show ?thesis by blast
qed

lemma an_object_lacking_power_to_move_this_appetite_cannot_elicit_its_love:
  fixes loves pleases goodFor moves :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes liking: "\<forall>p g. loves p g \<longrightarrow> pleases p g"
    and connatural: "\<forall>p g. pleases p g \<longrightarrow> goodFor p g"
    and reception: "\<forall>p g. pleases p g \<longrightarrow> moves p g" and inert: "\<not> moves person g"
  shows "\<not> loves person g"
proof
  assume h: "loves person g"
  have "goodFor person g \<and> moves person g"
    by (rule goodness_is_objective_cause_of_love[where loves=loves and pleasing=pleases and
      goodFor=goodFor and objectMoves=moves and p=person and g=g, OF liking connatural reception h])
  with inert show False by blast
qed

lemma being_loved_for_avowing_a_fault_does_not_require_being_loved_for_the_fault:
  fixes excludesPretense lovedFor :: "'a \<Rightarrow> bool"
  assumes "excludesPretense avowal" "\<not> excludesPretense fault" "\<And>a. lovedFor a \<longleftrightarrow> excludesPretense a"
  shows "lovedFor avowal \<and> \<not> lovedFor fault \<and> avowal \<noteq> fault"
  using assms by blast

lemma the_same_good_can_please_through_apprehension_under_the_account_of_beauty:
  fixes pleasesInKnowing pleasesAppetite :: "'a \<Rightarrow> bool"
  assumes "pleasesInKnowing song" "\<And>x. pleasesInKnowing x \<Longrightarrow> pleasesAppetite x"
  shows "(\<exists>x. pleasesInKnowing x \<and> pleasesAppetite x) \<and> \<not> (\<forall>x. pleasesInKnowing x \<longrightarrow> \<not> pleasesAppetite x)"
  using assms by blast

end
