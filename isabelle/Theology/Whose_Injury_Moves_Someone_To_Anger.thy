theory Whose_Injury_Moves_Someone_To_Anger
  imports The_Measure_Of_Redress_And_The_Persistence_Of_Hatred Moral_Anger_Causes The_Anger_Of_Matthew_And_The_Order_Of_Voluntary_Passion_Disputed
begin

lemma the_wrong_one_seeks_to_redress_must_be_taken_as_ones_own_concern:
  fixes anger redress resistsAsOwn :: "'p \<Rightarrow> 'e \<Rightarrow> bool" and wrong :: "'e \<Rightarrow> bool"
  assumes aim: "\<forall>x i. anger x i \<longrightarrow> redress x i"
    and prior: "\<forall>x i. redress x i \<longrightarrow> wrong i"
    and motive: "\<forall>x i. redress x i \<longrightarrow> resistsAsOwn x i"
  shows "(anger p e \<longrightarrow> wrong e \<and> resistsAsOwn p e) \<and> (\<not> resistsAsOwn p e \<longrightarrow> \<not> anger p e)"
proof
  show "anger p e \<longrightarrow> wrong e \<and> resistsAsOwn p e" using aim prior motive by blast
  show "\<not> resistsAsOwn p e \<longrightarrow> \<not> anger p e"
    using anger_takes_the_injury_personally[OF aim motive, of p e] by blast
qed

lemma hostility_at_someones_character_can_arise_without_a_personal_motive_for_redress:
  fixes anger redress concerns :: "'p \<Rightarrow> 'e \<Rightarrow> bool" and wrong :: "'e \<Rightarrow> bool"
    and judgesCharacter hostile :: "'p \<Rightarrow> bool"
  assumes aim: "\<forall>x i. anger x i \<longrightarrow> redress x i"
    and prior: "\<forall>x i. redress x i \<longrightarrow> wrong i"
    and motive: "\<forall>x i. redress x i \<longrightarrow> concerns x i"
    and assessment: "judgesCharacter observer" and enmity: "\<forall>x. judgesCharacter x \<longrightarrow> hostile x"
    and unrelated: "\<not> concerns observer e"
  shows "hostile observer \<and> \<not> anger observer e"
  using the_wrong_one_seeks_to_redress_must_be_taken_as_ones_own_concern[OF aim prior motive, of observer e]
    assessment enmity unrelated by blast

lemma the_judgment_named_by_the_psalm_is_compatible_with_the_immunity_asserted_in_job:
  fixes goal :: "'p \<Rightarrow> 'g" and mode :: "'p \<Rightarrow> 'm" and sensitive :: "'m \<Rightarrow> bool"
    and judges harmed :: "'p \<Rightarrow> bool"
  assumes likeness: "goal human = goal god" and passion: "sensitive (mode human)"
    and simplicity: "\<not> sensitive (mode god)" and psalm: "judges god" and job: "\<not> harmed god"
  shows "judges god \<and> \<not> harmed god \<and> goal human = goal god \<and> mode human \<noteq> mode god"
  using psalm job the_divine_and_human_desire_for_good_can_share_an_end_while_only_the_human_mode_involves_sensitive_appetite[where goal=goal and mode=mode and human=human and god=god and sensitive=sensitive, OF likeness passion simplicity]
  by blast

lemma contemning_a_command_and_harming_a_protected_person_each_give_a_wrong_against_god:
  fixes contemns againstGod damagesGod :: "'a \<Rightarrow> bool" and harms :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and protected :: "'p \<Rightarrow> bool"
  assumes command_rule: "\<forall>a. contemns a \<longrightarrow> againstGod a"
    and care: "\<forall>a p. harms a p \<longrightarrow> protected p \<longrightarrow> againstGod a"
    and immune: "\<forall>a. \<not> damagesGod a" and disregard: "contemns a"
    and injury: "harms b p" and kept: "protected p"
  shows "(againstGod a \<and> \<not> damagesGod a) \<and> (againstGod b \<and> \<not> damagesGod b) \<and>
      \<not> (\<forall>act. againstGod act \<longrightarrow> damagesGod act)"
  using assms by blast

lemma common_nature_can_make_an_injury_to_a_stranger_concern_a_bystander:
  fixes kin friend sharesNature :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and hit concerns :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes connection: "\<forall>x y i. (kin x y \<or> friend x y \<or> sharesNature x y) \<longrightarrow> hit y i \<longrightarrow> concerns x i"
    and strangers: "\<not> kin observer stranger \<and> \<not> friend observer stranger"
    and common: "sharesNature observer stranger" and victim: "hit stranger e" and untouched: "\<not> hit observer e"
  shows "(\<forall>x y i. (kin x y \<or> friend x y) \<longrightarrow> hit y i \<longrightarrow> concerns x i) \<and>
    ((\<not> kin observer stranger \<and> \<not> friend observer stranger) \<and> concerns observer e) \<and>
    \<not> (\<forall>x i. concerns x i \<longrightarrow> hit x i)"
  using assms by blast

lemma contempt_for_philosophy_can_be_taken_personally_by_a_student_who_suffers_no_direct_harm:
  fixes studies owns feelsSlighted :: "'p \<Rightarrow> 's \<Rightarrow> bool" and despised :: "'s \<Rightarrow> bool"
    and damaged :: "'p \<Rightarrow> bool"
  assumes identifies: "\<forall>p s. studies p s \<longrightarrow> owns p s"
    and interprets: "\<forall>p s. owns p s \<longrightarrow> despised s \<longrightarrow> feelsSlighted p s"
    and pursuit: "studies student philosophy" and slight: "despised philosophy" and unhurt: "\<not> damaged student"
  shows "owns student philosophy \<and> feelsSlighted student philosophy \<and>
    \<not> (\<forall>p s. feelsSlighted p s \<longrightarrow> damaged p)"
  using assms by blast

lemma the_insulter_can_read_an_act_of_contempt_into_silence_without_establishing_the_intention:
  fixes silent readsContempt imputesAct intended :: "'e \<Rightarrow> bool"
  assumes act: "\<forall>e. readsContempt e \<longrightarrow> imputesAct e"
    and first: "silent misread \<and> readsContempt misread \<and> \<not> intended misread"
    and other: "silent quiet \<and> \<not> readsContempt quiet"
  shows "imputesAct misread \<and> misread \<noteq> quiet \<and>
    \<not> (\<forall>e. silent e \<longrightarrow> readsContempt e) \<and> \<not> (\<forall>e. imputesAct e \<longrightarrow> intended e)"
  using assms by blast

lemma the_same_loss_can_be_sought_in_redress_of_a_prior_wrong_and_under_a_different_description_in_hatred:
  fixes aims redresses :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes same: "aims anger loss \<and> aims hatred loss" and ill: "asHarm hatred" and redress: "asJust anger"
    and bare: "\<forall>a. asHarm a \<longrightarrow> unconditional a" and qualification: "\<forall>a. asJust a \<longrightarrow> \<not> unconditional a"
    and justice: "\<And>a. asJust a \<Longrightarrow> measured a \<Longrightarrow> eligible a" and limit: "\<And>a. eligible a \<Longrightarrow> \<not> unconditional a"
    and prior: "\<forall>a i. redresses a i \<longrightarrow> wrong i" and occasion: "redresses anger injury"
  shows "wrong injury \<and> anger \<noteq> hatred \<and> (measured anger \<longrightarrow> eligible anger) \<and> \<not> eligible hatred"
  using unqualified_ill_will_and_apparently_just_redress_can_differ_in_eligibility_for_justice[where aims=aims and anger=anger and hatred=hatred and loss=loss and asHarm=asHarm and asJust=asJust and unconditional=unconditional and measured=measured and eligible=eligible, OF same ill redress bare qualification justice limit]
    prior occasion by blast

end
