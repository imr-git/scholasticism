theory An_Insult_To_The_Orator_And_The_Grief_Of_The_Sick
  imports Moral_Anger_Causes Moral_Sorrow_Remedies Whose_Injury_Moves_Someone_To_Anger
begin

lemma the_orator_and_the_sick_person_can_be_disposed_to_anger_by_independent_routes:
  fixes slightedInArt vulnerable seesInjustice grieves disposed :: "'p \<Rightarrow> bool"
  assumes insult: "slightedInArt orator" and ill: "vulnerable patient"
    and mismatch: "\<forall>x. slightedInArt x \<longrightarrow> seesInjustice x" and injury: "\<forall>x. vulnerable x \<longrightarrow> grieves x"
    and motive: "\<forall>x. seesInjustice x \<longrightarrow> disposed x" and affection: "\<forall>x. grieves x \<longrightarrow> disposed x"
    and resilient: "\<not> vulnerable orator" and unconnected: "\<not> slightedInArt patient"
  shows "(disposed orator \<and> disposed patient) \<and> \<not> (\<forall>x. disposed x \<longrightarrow> vulnerable x) \<and>
    \<not> (\<forall>x. disposed x \<longrightarrow> slightedInArt x)"
  using excellence_and_vulnerability_can_both_favor_anger[where slightAtExcellence=slightedInArt
    and vulnerable=vulnerable and perceivesInjustice=seesInjustice and grieves=grieves and disposedToAnger=disposed,
    OF insult ill mismatch injury motive affection] resilient unconnected by blast

lemma manifest_excellence_can_increase_the_reason_for_anger_while_preventing_grief_at_loss:
  fixes secure slighted feelsLoss grieves undulySlighted angry :: "'e \<Rightarrow> bool"
  assumes confidence: "secure e" and affront: "slighted e"
    and retains: "\<forall>i. secure i \<longrightarrow> \<not> feelsLoss i"
    and disproportion: "\<forall>i. secure i \<longrightarrow> slighted i \<longrightarrow> undulySlighted i"
    and loss: "\<forall>i. grieves i \<longrightarrow> feelsLoss i" and sorrow: "\<forall>i. angry i \<longrightarrow> grieves i"
  shows "undulySlighted e \<and> \<not> grieves e \<and> \<not> angry e \<and> \<not> (\<forall>i. undulySlighted i \<longrightarrow> angry i)"
  using assms by blast

lemma identical_mocking_words_need_not_give_two_hearers_the_same_ground_for_anger:
  fixes words :: "'e \<Rightarrow> 'w" and suspectsDefect feelsLoss readsContempt ignorance :: "'e \<Rightarrow> bool"
  assumes shared: "words first = words second" and suspects: "suspectsDefect first"
    and stings: "\<forall>e. suspectsDefect e \<longrightarrow> feelsLoss e" and firstReading: "readsContempt first"
    and excuse: "ignorance second" and changed: "\<forall>e. ignorance e \<longrightarrow> \<not> readsContempt e"
  shows "feelsLoss first \<and> \<not> readsContempt second \<and>
    \<not> (\<forall>a b. words a = words b \<longrightarrow> (readsContempt a \<longleftrightarrow> readsContempt b))"
  using assms by blast

lemma indignation_at_undeserved_good_fortune_can_occur_without_anger_over_a_personal_injury:
  fixes anger redress resistsAsOwn :: "'p \<Rightarrow> 'e \<Rightarrow> bool" and wrong :: "'e \<Rightarrow> bool"
    and observesMismatch indignant :: "'p \<Rightarrow> bool"
  assumes aim: "\<forall>x i. anger x i \<longrightarrow> redress x i" and prior: "\<forall>x i. redress x i \<longrightarrow> wrong i"
    and motive: "\<forall>x i. redress x i \<longrightarrow> resistsAsOwn x i"
    and sees: "observesMismatch p" and distress: "\<forall>x. observesMismatch x \<longrightarrow> indignant x"
    and unrelated: "\<not> resistsAsOwn p e"
  shows "indignant p \<and> \<not> anger p e \<and> \<not> (\<forall>x. indignant x \<longrightarrow> anger x e)"
proof -
  have calm: "\<not> anger p e" using the_wrong_one_seeks_to_redress_must_be_taken_as_ones_own_concern[OF aim prior motive, of p e] unrelated by blast
  then show ?thesis using sees distress by blast
qed

lemma relief_from_sorrow_at_a_celebration_can_coexist_with_a_reason_to_resent_an_insult:
  fixes pleasant repose relievesSorrow recreation success hope insultsExcellence reasonToResent :: "'e \<Rightarrow> bool"
  assumes rest1: "\<And>x. pleasant x \<Longrightarrow> repose x" and rest2: "\<And>x. repose x \<Longrightarrow> relievesSorrow x"
    and peace: "\<forall>e. (recreation e \<or> success e \<or> hope e) \<longrightarrow> pleasant e"
    and respect: "\<forall>e. insultsExcellence e \<longrightarrow> reasonToResent e"
    and occasion: "recreation e \<or> success e \<or> hope e" and slight: "insultsExcellence e"
  shows "relievesSorrow e \<and> reasonToResent e \<and> \<not> (\<forall>i. relievesSorrow i \<longrightarrow> \<not> reasonToResent i)"
proof -
  interpret rest: Moral_Sorrow_Remedies.account pleasant repose relievesSorrow
    by (unfold_locales; fact)
  have happy: "pleasant e" using occasion peace by blast
  have relief: "relievesSorrow e" by (rule rest.pleasure_as_rest[OF happy])
  then show ?thesis using respect slight by blast
qed

end
