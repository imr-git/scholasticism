theory Being_And_Will
  imports Concrete_Predication Aquinas_RationalChoice
begin

lemma two_names_and_two_natures_can_designate_exactly_one_subject:
  assumes "word = man" "divine \<noteq> human"
  shows "(\<exists>p. \<forall>q. (q = word \<or> q = man) = (q = p)) \<and>
    \<not> (\<exists>n. \<forall>m. (m = divine \<or> m = human) = (m = n))" using assms by metis

lemma a_new_relation_to_humanity_preserves_personal_being:
  assumes eternal: "\<And>t. exists_at son t" and before: "\<not> human son False" and assumed: "human son True"
  shows "begins_between (human son) \<and> \<not> begins_between (exists_at son) \<and>
    (\<forall>a b. a = being son \<longrightarrow> b = being son \<longrightarrow> a = b)"
proof -
  have "begins_between (human son) \<and> \<not> begins_between (exists_at son)"
    by (rule becoming_human_presupposes_no_beginning_of_the_subject[OF eternal before assumed])
  thus ?thesis by simp
qed

lemma being_qualified_in_several_ways_does_not_multiply_the_subject:
  "\<exists>qualifies :: unit \<Rightarrow> bool \<Rightarrow> bool. qualifies () True \<and> qualifies () False \<and>
    (\<forall>p q. qualifies p True \<longrightarrow> qualifies q False \<longrightarrow> p = q)"
  by (rule exI[of _ "\<lambda>_ _. True"]) simp

lemma the_two_natures_require_distinct_natural_wills:
  assumes "intact human" "intact divine" "\<And>n. intact n \<Longrightarrow> \<exists>w. belongs w n"
    "\<And>w a b. belongs w a \<Longrightarrow> belongs w b \<Longrightarrow> a = b" "human \<noteq> divine"
  shows "\<exists>h d. belongs h human \<and> belongs d divine \<and> h \<noteq> d" using assms by blast

lemma sensitive_appetite_is_called_will_by_participation:
  assumes "sensitive sense" "rational reason" "obeys sense reason"
    "\<And>s r. obeys s r \<Longrightarrow> rational r \<Longrightarrow> participates s" "\<And>f. sensitive f \<Longrightarrow> \<not> rational f"
  shows "participates sense \<and> sense \<noteq> reason" using assms by blast

lemma different_acts_of_will_in_the_same_rational_power:
  fixes end_act means_act :: "'a" and simple discursive :: "'c"
    and partner :: "'a \<Rightarrow> 'c" and cognitive_power :: "'c \<Rightarrow> 'c"
    and appetitive_power :: "'a \<Rightarrow> 'a" and proportion :: "'c \<Rightarrow> 'a"
  assumes end_partner: "partner end_act = simple" and means_partner: "partner means_act = discursive"
    and distinct: "simple \<noteq> discursive" and unity: "cognitive_power simple = cognitive_power discursive"
    and correspondence: "\<forall>a. appetitive_power a = proportion (cognitive_power (partner a))"
  shows "end_act \<noteq> means_act \<and> appetitive_power end_act = appetitive_power means_act"
proof -
  have "appetitive_power end_act = appetitive_power means_act"
    by (rule willing_and_choosing_share_the_same_appetitive_power[OF end_partner means_partner unity correspondence])
  with end_partner means_partner distinct show ?thesis by auto
qed

lemma rational_election_exhibits_free_choice:
  assumes "\<exists>a. wills_means christ a" "\<And>p a. wills_means p a \<Longrightarrow> elects p a"
    "\<And>p a. elects p a \<Longrightarrow> free_choice p"
  shows "free_choice christ \<and> (\<exists>a. elects christ a)" using assms by blast

lemma a_single_event_can_be_accepted_and_refused_under_different_respects:
  "\<exists>wills :: bool \<Rightarrow> unit \<Rightarrow> bool. \<not> wills False () \<and> wills True ()"
  by (rule exI[of _ "\<lambda>for_end _. for_end"]) simp

lemma natural_recoil_need_not_oppose_the_execution_of_a_higher_end:
  assumes "recoil motion" "wills_end g" "\<And>m g. conflict m g \<Longrightarrow> rejects m g \<or> obstructs m g"
    "\<not> rejects motion g" "\<not> obstructs motion g"
  shows "recoil motion \<and> wills_end g \<and> \<not> conflict motion g" using assms by blast

end
