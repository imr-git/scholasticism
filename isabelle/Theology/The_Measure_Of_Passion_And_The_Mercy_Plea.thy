theory The_Measure_Of_Passion_And_The_Mercy_Plea
  imports Moral_Virtue_Passion Charity_And_Mercy
begin

lemma an_episode_can_be_an_act_of_the_disposition_without_being_that_disposition:
  fixes passion episode abiding virtue :: "'d \<Rightarrow> bool" and produces :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes motion: "passion grief" and movement: "\<forall>d. passion d \<longrightarrow> episode d"
    and principle: "\<forall>d. virtue d \<longrightarrow> abiding d" and different: "\<forall>d. episode d \<longrightarrow> \<not> abiding d"
    and habit: "virtue mercy" and exercise: "produces mercy grief"
  shows "(produces mercy grief \<and> \<not> virtue grief) \<and> mercy \<noteq> grief"
proof -
  have distinct: "\<not> virtue grief" by (rule passion_as_movement_differs_from_the_habit[where passion=passion and episode=episode and abiding=abiding and virtue=virtue and x=grief, OF motion movement principle different])
  show ?thesis using distinct habit exercise by auto
qed

lemma sharing_goodness_does_not_reverse_the_order_from_reason_to_appetite:
  fixes passion good :: "'d \<Rightarrow> bool" and origin target :: "'d \<Rightarrow> 'p"
  assumes powers: "reason \<noteq> appetite"
    and movements: "passion ordered \<and> good ordered \<and> passion disordered \<and> \<not> good disordered"
    and movement: "origin ordered = appetite \<and> target ordered = reason"
    and direction: "good directing \<and> origin directing = reason \<and> target directing = appetite"
  shows "\<not> (\<forall>d. passion d \<longrightarrow> good d) \<and> (good ordered \<and> good directing \<and> ordered \<noteq> directing) \<and>
    target directing = origin ordered"
  using assms by auto

lemma the_disposition_can_establish_a_mean_without_itself_becoming_an_intermediate_passion:
  fixes measured passion :: "'d \<Rightarrow> bool" and forms :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes rule_forms: "forms virtue affect" and mean: "measured affect \<and> passion affect" and source: "\<not> passion virtue"
  shows "(\<exists>x. forms virtue x \<and> measured x \<and> passion x) \<and> virtue \<noteq> affect \<and>
    \<not> (\<forall>h x. forms h x \<longrightarrow> measured x \<longrightarrow> passion x \<longrightarrow> passion h)"
  using assms by auto

lemma an_episode_may_count_as_a_vicious_act_without_being_the_vice_of_its_agent:
  fixes anger violates viciousAct viceHabit :: "'d \<Rightarrow> bool"
  assumes two: "anger rash \<and> anger measured" and rashness: "violates rash" and ordered: "\<not> violates measured"
    and criterion: "\<forall>d. anger d \<longrightarrow> (viciousAct d = violates d)" and episodes: "\<forall>d. anger d \<longrightarrow> \<not> viceHabit d"
  shows "(viciousAct rash \<and> \<not> viceHabit rash) \<and> (anger measured \<and> \<not> viciousAct measured) \<and> \<not> (\<forall>d. viciousAct d \<longrightarrow> viceHabit d)"
  using assms by auto

lemma assistance_and_pardon_share_a_condition_which_a_bare_feeling_of_pity_cannot_guarantee:
  fixes assists pardons justice governed virtuous grieves :: "'a \<Rightarrow> bool"
  assumes relief_given: "assists alms \<and> justice alms" and pardon: "pardons forgiveness \<and> justice forgiveness"
    and rule_mercy: "\<forall>a. (assists a \<or> pardons a) \<longrightarrow> justice a \<longrightarrow> governed a"
    and virt: "\<forall>a. governed a \<longrightarrow> virtuous a" and affect: "grieves partiality \<and> \<not> justice partiality"
    and due: "\<forall>a. virtuous a \<longrightarrow> justice a"
  shows "(virtuous alms \<and> virtuous forgiveness) \<and> (grieves partiality \<and> \<not> virtuous partiality) \<and> \<not> (\<forall>a. grieves a \<longrightarrow> virtuous a)"
proof -
  have helping: "\<forall>a. assists a \<longrightarrow> justice a \<longrightarrow> governed a" using rule_mercy by blast
  have first: "virtuous alms" by (rule merciful_relief_can_be_governed_by_reason_and_preserve_justice[where relievesNeed=assists and preservesJustice=justice and regulated=governed and virtuous=virtuous and act=alms, OF conjunct1[OF relief_given] conjunct2[OF relief_given] helping virt])
  show ?thesis using first pardon rule_mercy virt affect due by auto
qed

end
