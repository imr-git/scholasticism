theory After_The_Bath_And_After_Sleep
  imports The_Heart_The_Bones_And_The_Motion_Of_Life Moral_Sorrow_Remedies The_Flute_And_The_Contrary_Rest
begin

lemma restoring_vital_motion_opposes_the_bodily_obstruction_in_the_account_of_sorrow:
  fixes grieves withdraws obstructs affected harms :: "'t \<Rightarrow> bool"
    and restores :: "'r \<Rightarrow> bool" and counters eases :: "'r \<Rightarrow> 't \<Rightarrow> bool"
  assumes grief: "grieves loss" and retreat: "\<forall>t. grieves t \<longrightarrow> withdraws t"
    and contraction: "\<forall>t. withdraws t \<longrightarrow> obstructs t" and opposition: "\<forall>t. obstructs t \<longrightarrow> harms t"
    and embodied: "\<And>t. harms t \<Longrightarrow> affected t" and restoration: "restores remedy"
    and repair: "\<And>r t. restores r \<Longrightarrow> obstructs t \<Longrightarrow> counters r t"
    and effect: "\<And>r t. counters r t \<Longrightarrow> eases r t"
  shows "(harms loss \<and> affected loss) \<and> (counters remedy loss \<and> eases remedy loss)"
  using sorrow_harms_the_organism_on_the_hypothesis_that_withdrawal_obstructs_its_vital_motion[where p=loss and grieves=grieves and withdraws=withdraws and obstructs=obstructs and vitalHarm=harms and affected=affected, OF grief retreat contraction opposition embodied] restoration repair effect by blast

context Moral_Sorrow_Remedies.account
begin

lemma bodily_restoration_can_supply_a_good_perceived_by_the_mourner:
  assumes restored: "restores after" and known: "perceived after"
    and fitting: "\<forall>t. restores t \<longrightarrow> perceived t \<longrightarrow> pleasant t"
  shows "pleasant after \<and> relieves_sorrow after"
  using restoration_and_pleasure[where restores=restores and perceived=perceived, OF restored known fitting] assms by blast

end

lemma the_bath_left_augustine_as_grieved_as_before_while_sleep_brought_partial_relief:
  fixes grief :: "'t \<Rightarrow> nat"
  assumes unchanged: "grief bath = grief beforeBath" and eased: "grief waking < grief bath"
    and remaining: "0 < grief waking"
  shows "(grief bath = grief beforeBath \<and> 0 < grief waking \<and> grief waking < grief beforeBath) \<and>
    \<not> (\<forall>t. t = bath \<or> t = waking \<longrightarrow> grief t < grief beforeBath)"
  using assms by auto

lemma remedies_that_preclude_one_another_at_a_time_can_share_an_effect:
  fixes sleeps rests attentive contemplates relieves :: "'t \<Rightarrow> bool"
  assumes asleep: "sleeps night" and sleepRest: "\<And>t. sleeps t \<Longrightarrow> rests t"
    and unavailable: "\<And>t. rests t \<Longrightarrow> \<not> attentive t" and needs: "\<And>t. contemplates t \<Longrightarrow> attentive t"
    and awake: "contemplates meditation" and sleepHelps: "\<And>t. sleeps t \<Longrightarrow> relieves t"
    and truthHelps: "\<And>t. contemplates t \<Longrightarrow> relieves t"
  shows "(\<not> contemplates night \<and> \<not> sleeps meditation) \<and> (relieves night \<and> relieves meditation) \<and> night \<noteq> meditation"
  using a_welcome_competing_activity_can_exclude_the_attention_needed_for_an_argument[where now=night and enjoysMusic=sleeps and listening=rests and attentive=attentive and followsArgument=contemplates, OF asleep sleepRest unavailable needs] assms by blast

lemma an_outward_treatment_reaches_the_heart_through_the_good_disposition_it_produces:
  fixes outward disposes reachesHeart :: "'t \<Rightarrow> bool"
  assumes "outward effective \<and> disposes effective" "outward ineffective \<and> \<not> reachesHeart ineffective"
    "\<And>t. disposes t \<Longrightarrow> reachesHeart t"
  shows "(outward effective \<and> reachesHeart effective) \<and> \<not> (\<forall>t. outward t \<longrightarrow> reachesHeart t) \<and> \<not> disposes ineffective"
  using assms by blast

end
