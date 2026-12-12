theory The_Time_Of_Enjoyment_And_Its_Possession
  imports Moral_Delight
begin

lemma duration_through_a_changing_possession_does_not_make_the_delight_successive_in_its_definition:
  assumes attained: "atTerm d" and complete: "\<forall>a. atTerm a \<longrightarrow> \<not> successive a"
    and time: "\<forall>a. intrinsic a \<longrightarrow> successive a" and changeable: "varies d"
    and duration: "\<And>a. varies a \<Longrightarrow> incidental a"
  shows "incidental d \<and> \<not> intrinsic d \<and> \<not> (\<forall>a. incidental a \<longrightarrow> intrinsic a)"
proof -
  have limit: "\<not> intrinsic d" by (rule delight_at_a_terminus_is_not_successive_in_itself[where
    atTerm=atTerm and involvesSuccession=successive and intrinsicallyTemporal=intrinsic and x=d,
    OF attained complete time])
  from limit changeable duration show ?thesis by blast
qed

lemma constancy_of_an_object_and_constancy_of_its_possession_are_distinct_conditions:
  shows "(\<exists>(obj :: bool \<Rightarrow> nat) (possessed :: bool \<Rightarrow> bool) (enjoyed :: bool \<Rightarrow> bool).
    obj False = obj True \<and> (\<forall>t. enjoyed t \<longleftrightarrow> possessed t) \<and> \<not> enjoyed False \<and> enjoyed True) \<and>
    (\<forall> (possessed::bool \<Rightarrow> bool) (enjoyed::bool \<Rightarrow> bool). (\<forall>t. enjoyed t \<longleftrightarrow> possessed t) \<longrightarrow>
    (possessed False \<longleftrightarrow> possessed True) \<longrightarrow> (enjoyed False \<longleftrightarrow> enjoyed True))"
  by (intro conjI, rule exI[of _ "\<lambda>_. 1"], rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. t"], simp, blast)

lemma an_approach_and_a_completed_appetitive_act_can_share_a_genus_but_differ_in_succession:
  assumes "passion approach \<and> passion delight" "successive approach" "\<not> successive delight"
  shows "approach \<noteq> delight \<and> (\<exists>a. passion a \<and> successive a) \<and>
    (\<exists>a. passion a \<and> \<not> successive a) \<and> \<not> (\<forall>a. passion a \<longrightarrow> successive a)"
  using assms by blast

lemma a_complete_delight_can_persist_for_a_measured_interval_and_then_cease:
  fixes last :: nat
  shows "\<exists>completeAt. (\<forall>t. t \<le> last \<longrightarrow> completeAt t) \<and> completeAt 0 \<and>
    completeAt last \<and> \<not> completeAt (last+1)"
  by (rule exI[of _ "\<lambda>t. t \<le> last"]) simp

lemma a_complete_act_with_wholly_immutable_possession_excludes_both_ways_of_being_temporal:
  assumes attained: "atTerm d" and complete: "\<forall>a. atTerm a \<longrightarrow> \<not> successive a"
    and time: "\<forall>a. intrinsic a \<longrightarrow> successive a" and immutable: "\<not> varies d"
    and indirect: "\<And>a. incidental a \<Longrightarrow> varies a" and division: "\<And>a. inTime a \<Longrightarrow> intrinsic a \<or> incidental a"
  shows "\<not> intrinsic d \<and> \<not> incidental d \<and> \<not> inTime d"
proof -
  have direct: "\<not> intrinsic d" by (rule delight_at_a_terminus_is_not_successive_in_itself[where
    atTerm=atTerm and involvesSuccession=successive and intrinsicallyTemporal=intrinsic and x=d,
    OF attained complete time])
  from direct immutable indirect division show ?thesis by blast
qed

end
