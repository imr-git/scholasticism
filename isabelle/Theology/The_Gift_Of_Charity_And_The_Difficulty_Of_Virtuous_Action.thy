theory The_Gift_Of_Charity_And_The_Difficulty_Of_Virtuous_Action
  imports Two_Orders_Of_Ends_And_The_Need_For_Charity Lombard_Wisdom_And_Connected_Virtues_Arguments
begin

lemma divine_provision_equips_the_recipient_in_each_kind_at_the_time_of_the_gift:
  fixes charity :: "'s \<Rightarrow> bool" and ordered :: "'s \<Rightarrow> 'w \<Rightarrow> bool"
    and needs :: "'w \<Rightarrow> 'h \<Rightarrow> bool" and infused :: "'s \<Rightarrow> 'h \<Rightarrow> bool"
  assumes gift: "charity atGift" and ends: "\<forall>s. charity s \<longrightarrow> (\<forall>w. ordered s w)"
    and kinds: "\<And>w. \<exists>h. needs w h"
    and provision: "\<And>s w h. ordered s w \<Longrightarrow> needs w h \<Longrightarrow> infused s h"
  shows "\<forall>w. \<exists>h. needs w h \<and> infused atGift h"
  apply (rule charity_is_accompanied_by_operative_habits[where charity=charity and
    ordered=ordered and equipped="\<lambda>s w h. needs w h \<and> infused s h" and a=atGift])
  using gift ends kinds provision by blast+

lemma the_two_directions_through_charity_connect_infused_virtues_and_explain_their_loss:
  fixes virtue :: "'s \<Rightarrow> 'v \<Rightarrow> bool"
  assumes initial: "virtue before held" and choice: "\<And>s v. virtue s v \<Longrightarrow> prudent s"
    and principle: "\<And>s. prudent s \<Longrightarrow> rightEnd s" and rectitude: "\<And>s. rightEnd s \<Longrightarrow> charity s"
    and accompaniment: "\<forall>s. charity s \<longrightarrow> (\<forall>v. virtue s v)" and sin: "mortal after"
    and deprivation: "\<And>s. mortal s \<Longrightarrow> \<not> charity s"
  shows "(\<forall>v. virtue before v) \<and> (\<forall>v. \<not> virtue after v)"
proof -
  have req: "virtue s v \<longrightarrow> charity s" for s v
  proof -
    have "(virtue s v \<longrightarrow> charity s) \<and> (\<not> charity s \<longrightarrow> (\<forall>w. \<not> virtue s w))"
      by (rule the_dependence_of_infused_prudence_on_charity_reaches_every_virtue_requiring_it
        [where prudent=prudent and rightUltimate=rightEnd, OF choice principle rectitude])
    then show ?thesis by simp
  qed
  have required: "\<forall>s v. virtue s v \<longrightarrow> charity s" using req by blast
  have connected: "\<forall>s v w. virtue s v \<longrightarrow> virtue s w"
    by (rule charity_as_a_necessary_and_fruitful_root_connects_the_virtues
      [where has=virtue and charity=charity, OF required accompaniment])
  from connected initial required sin deprivation show ?thesis by blast
qed

lemma a_good_principal_agent_with_an_unfit_instrument_defeats_sufficiency_for_execution:
  assumes "rightAim task" "\<not> fitInstrument task" "\<And>a. perfectExecution a \<Longrightarrow> fitInstrument a"
  shows "rightAim task \<and> \<not> perfectExecution task \<and> \<not> (\<forall>a. rightAim a \<longrightarrow> perfectExecution a)"
  using assms by blast

lemma the_argument_from_fulfilment_reaches_each_habit_through_the_kind_of_act_commanded:
  assumes "charity" "charity \<Longrightarrow> fulfilled" "\<And>v. \<exists>a. belongs a v"
    "\<And>a v. belongs a v \<Longrightarrow> commanded a" "\<And>a. fulfilled \<Longrightarrow> commanded a \<Longrightarrow> able a"
    "\<And>v. (\<exists>a. belongs a v) \<Longrightarrow> (\<forall>a. belongs a v \<longrightarrow> able a) \<Longrightarrow> habit v"
  shows "\<forall>v. habit v"
  using assms by blast

lemma an_impediment_to_exercise_defeats_the_inference_from_difficulty_to_absence_of_habit:
  assumes "habit s" "impeded s" "\<And>t. impeded t \<Longrightarrow> \<not> facility t"
  shows "habit s \<and> \<not> facility s \<and> \<not> (\<forall>t. \<not> facility t \<longrightarrow> \<not> habit t)"
  using assms by blast

lemma the_difficulty_left_by_past_acts_is_compatible_with_infusion_and_excludes_completed_contrary_training:
  assumes "infused now" "residual now" "\<And>s. trained s \<Longrightarrow> \<not> residual s"
  shows "infused now \<and> residual now \<and> \<not> trained now"
  using assms by blast

lemma a_difficult_act_can_please_for_the_sake_of_charity_without_being_pleasant_in_itself:
  assumes "fromCharity act" "impeded act"
    "\<And>a. fromCharity a \<Longrightarrow> forTheEnd a" "\<And>a. impeded a \<Longrightarrow> \<not> inItself a"
  shows "(forTheEnd act \<and> \<not> inItself act) \<and> \<not> (\<forall>a. forTheEnd a \<longrightarrow> inItself a)"
  using assms by blast

end
