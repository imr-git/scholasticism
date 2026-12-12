theory The_Refugees_Return_And_The_Removal_Of_The_Barrier
  imports Lombard_Two_Wills_And_Merit_Arguments Aquinas_TertiaRedemption Prior_Love_Opened_Access_And_The_Glory_Of_The_Body
begin

lemma the_right_of_return_in_numbers_figures_heavenly_access_while_the_two_barriers_require_distinct_grounds_of_removal:
  fixes refugee :: "'person"
    and before after :: "'stage"
    and sheltered permitted :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
    and priestDied :: "'stage \<Rightarrow> bool"
    and pilgrim :: "'person"
    and participates commonBar personalBar access :: "'person \<Rightarrow> bool"
  assumes shelter: "sheltered refugee before \<and> sheltered refugee after"
    and earlier: "\<not> priestDied before"
    and later: "priestDied after"
    and statute: "\<forall>p t. sheltered p t \<longrightarrow> (permitted p t \<longleftrightarrow> priestDied t)"
    and price: "\<not> commonBar pilgrim"
    and participation: "participates pilgrim"
    and remission: "\<forall>p. participates p \<longrightarrow> \<not> personalBar p"
    and gate: "\<forall>p. \<not> commonBar p \<longrightarrow> \<not> personalBar p \<longrightarrow> access p"
  shows "(sheltered refugee before \<and> \<not> permitted refugee before \<and> permitted refugee after) \<and> (\<not> commonBar pilgrim \<and> \<not> personalBar pilgrim \<and> access pilgrim) \<and> \<not> (\<forall>p t. sheltered p t \<longrightarrow> permitted p t)"
proof -
 note refuge = the_high_priests_death_changes_the_refugees_right_of_return_under_the_law_of_the_city_of_refuge[where fugitive=refugee and before=before and after=after and sheltered=sheltered and canReturn=permitted and priestHasDied=priestDied, OF shelter earlier later statute]
 have individual: "\<not> personalBar pilgrim" using participation remission by blast
 note opens = removal_of_both_barriers_makes_the_gate_open_under_the_stated_definition[where person=pilgrim and commonBar=commonBar and personalBar=personalBar and access=access, OF price individual gate]
 show ?thesis using refuge price individual opens by blast
qed

lemma permission_to_return_does_not_by_itself_assign_the_work_of_opening_and_introducing_to_the_same_event:
  fixes refugee :: "'person"
    and before after :: "'stage"
    and sheltered permitted :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
    and priestDied :: "'stage \<Rightarrow> bool"
    and passion ascension :: "'event"
    and removes leads contributes :: "'event \<Rightarrow> bool"
  assumes shelter: "sheltered refugee before \<and> sheltered refugee after"
    and earlier: "\<not> priestDied before"
    and later: "priestDied after"
    and statute: "\<forall>p t. sheltered p t \<longrightarrow> (permitted p t \<longleftrightarrow> priestDied t)"
    and redemption: "removes passion"
    and introduction: "leads ascension"
    and firstRole: "\<forall>e. removes e \<longrightarrow> contributes e"
    and secondRole: "\<forall>e. leads e \<longrightarrow> contributes e"
    and events: "passion \<noteq> ascension"
  shows "(permitted refugee after \<and> (\<exists>exercised. (\<forall>p t. exercised p t \<longrightarrow> permitted p t) \<and> \<not> exercised refugee after)) \<and> ((contributes passion \<and> contributes ascension) \<and> \<not> (\<forall>e f. contributes e \<longrightarrow> contributes f \<longrightarrow> e = f))"
proof -
 note refuge = the_high_priests_death_changes_the_refugees_right_of_return_under_the_law_of_the_city_of_refuge[where fugitive=refugee and before=before and after=after and sheltered=sheltered and canReturn=permitted and priestHasDied=priestDied, OF shelter earlier later statute]
 have unused: "\<exists>exercised. (\<forall>p t. exercised p t \<longrightarrow> permitted p t) \<and> \<not> exercised refugee after"
   by (rule exI[where x="\<lambda>p t. False"], simp)
 note roles = removing_the_obstacle_and_leading_into_possession_can_be_assigned_to_distinct_events[where passion=passion and ascension=ascension and removesBarrier=removes and leadsIn=leads and contributes=contributes, OF redemption introduction firstRole secondRole events]
 show ?thesis using refuge unused roles by blast
qed

end
