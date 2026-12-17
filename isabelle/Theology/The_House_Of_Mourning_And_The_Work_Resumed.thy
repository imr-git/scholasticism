theory The_House_Of_Mourning_And_The_Work_Resumed
  imports Moral_Sorrow_Value The_Burden_And_The_Hope_Of_Forgiveness The_Unwelcome_Task_And_The_Work_Of_Relief
begin

lemma repelling_an_evil_later_is_consistent_with_its_presence_when_grief_arises:
  fixes present repelled :: "'t \<Rightarrow> bool"
  assumes "present now" "repelled later" "\<And>t. repelled t \<Longrightarrow> \<not> present t"
  shows "(present now \<and> \<not> repelled now) \<and> (repelled later \<and> \<not> present later) \<and> now \<noteq> later"
  using assms by blast

lemma the_apostles_reason_for_rejoicing_selects_the_sorrow_that_leads_to_repentance:
  fixes grieves grievesAtSin rejects directed groundsJoy :: "'t \<Rightarrow> bool"
  assumes first: "grieves penitent \<and> grievesAtSin penitent" and second: "grieves other \<and> \<not> directed other"
    and turns: "\<forall>t. grievesAtSin t \<longrightarrow> rejects t" and amends: "\<forall>t. rejects t \<longrightarrow> directed t"
    and reason: "\<And>t. groundsJoy t = directed t"
  shows "(grieves penitent \<and> groundsJoy penitent) \<and> \<not> (\<forall>t. grieves t \<longrightarrow> groundsJoy t)"
  using sorrow_works_toward_repentance[where grievesAtSin=grievesAtSin and rejectsSin=rejects and directedToRepentance=directed and p=penitent, OF conjunct2[OF first] turns amends] first second reason by blast

lemma the_house_of_mourning_can_loosen_attachment_to_a_temporal_good_that_remains_good:
  fixes reminds considers loosens :: "'t \<Rightarrow> bool"
  assumes "reminds visit" "\<And>t. reminds t \<Longrightarrow> considers t" "\<And>t. considers t \<Longrightarrow> loosens t" "\<not> intrinsicallyBad"
  shows "(considers visit \<and> loosens visit) \<and> \<not> (loosens visit \<longrightarrow> intrinsicallyBad)"
  using assms by blast

lemma an_overwhelming_grief_that_prevents_flight_and_a_grief_that_spurs_it_are_consistent:
  fixes burdened hopes overwhelmed seeks :: "'t \<Rightarrow> bool"
  assumes first: "burdened able \<and> hopes able" and second: "burdened overcome \<and> overwhelmed overcome"
    and motive: "\<And>t. burdened t \<Longrightarrow> hopes t \<Longrightarrow> seeks t"
    and extinguishes: "\<forall>t. overwhelmed t \<longrightarrow> \<not> hopes t" and needs: "\<forall>t. seeks t \<longrightarrow> hopes t"
  shows "(seeks able \<and> \<not> seeks overcome) \<and> \<not> (\<forall>t. burdened t \<longrightarrow> \<not> seeks t)"
  using the_availability_of_hope_distinguishes_two_responses_to_a_present_burden[where a=able and b=overcome and burdened=burdened and hopes=hopes and overwhelmed=overwhelmed and seeks=seeks, OF first second motive extinguishes needs] first by blast

lemma an_added_reason_to_avoid_an_evil_also_makes_the_same_course_less_eligible:
  fixes worth evil sorrow :: nat
  assumes "0 < evil" "0 < sorrow" "sorrow \<le> worth"
  shows "(worth - sorrow < worth \<and> evil < evil + sorrow) \<and> (0 < evil \<and> 0 < sorrow)"
  using assms by auto

lemma grief_at_ceasing_work_can_strengthen_the_distinct_act_of_resuming_it:
  fixes grievesAtDoing grievesAtStopping :: "'t \<Rightarrow> bool" and effort ordinary :: "'t \<Rightarrow> nat" and performance :: "nat \<Rightarrow> nat"
  assumes dislikes: "grievesAtDoing unwelcome" and misses: "grievesAtStopping resumed"
    and reluctance: "\<And>t. grievesAtDoing t \<Longrightarrow> effort t < ordinary t"
    and renewed: "\<And>t. grievesAtStopping t \<Longrightarrow> ordinary t < effort t"
    and execution: "\<And>m n. m < n \<Longrightarrow> performance m < performance n"
  shows "performance (effort unwelcome) < performance (ordinary unwelcome) \<and>
    performance (ordinary resumed) < performance (effort resumed) \<and> unwelcome \<noteq> resumed"
proof -
  have first: "effort unwelcome < ordinary unwelcome \<and> performance (effort unwelcome) < performance (ordinary unwelcome)"
    using grief_at_the_work_itself_can_reduce_its_performance_through_the_will[where task=unwelcome and disliked=grievesAtDoing and application=effort and ordinary=ordinary and performance=performance, OF dislikes reluctance execution] .
  have second: "ordinary resumed < effort resumed" using renewed misses by simp
  have distinct: "unwelcome \<noteq> resumed" using first second by auto
  from first execution[OF second] distinct show ?thesis by blast
qed

end
