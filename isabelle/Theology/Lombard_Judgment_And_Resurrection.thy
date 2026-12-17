theory Lombard_Judgment_And_Resurrection
  imports Lombard_Marital_Bond_And_Kinship
begin

lemma putative_marriage_separates_childrens_status_from_the_bond:
  fixes unwitting :: "'union"
    and goodFaith impeded childrenLegitimate valid :: "'union \<Rightarrow> bool"
  assumes innocence: "goodFaith unwitting"
    and kin: "impeded unwitting"
    and recognition: "\<forall>u. goodFaith u \<longrightarrow> childrenLegitimate u"
    and firstOpinion: "\<forall>u. impeded u \<longrightarrow> \<not> valid u"
  shows "\<exists>u. childrenLegitimate u \<and> \<not> valid u"
  using assms by metis

lemma renewed_widowhood_defeats_a_two_marriage_ceiling:
  fixes widow :: "'person"
    and freeAfterDeath previouslyMarriedTwice mayRemarry :: "'person \<Rightarrow> bool"
  assumes secondDeath: "freeAfterDeath widow"
    and history: "previouslyMarriedTwice widow"
    and pauline: "\<forall>p. freeAfterDeath p \<longrightarrow> mayRemarry p"
  shows "\<not> (\<forall>p. previouslyMarriedTwice p \<longrightarrow> \<not> mayRemarry p)"
  using assms by metis

lemma immortality_of_survivors_does_not_decide_intervening_death:
  fixes instantDeath immediateChange :: "'reading"
    and immortal diesFirst :: "'reading \<Rightarrow> bool"
  assumes one: "immortal instantDeath \<and> diesFirst instantDeath"
    and other: "immortal immediateChange \<and> \<not> diesFirst immediateChange"
  shows "\<not> (\<forall>r. immortal r \<longrightarrow> diesFirst r) \<and> \<not> (\<forall>r. immortal r \<longrightarrow> \<not> diesFirst r)"
  using assms by metis

lemma restoration_to_one_body_need_not_restore_each_part_location:
  fixes piece :: "'matter"
    and beforePart afterPart :: "'matter \<Rightarrow> 'part"
    and beforeBody afterBody :: "'matter \<Rightarrow> 'person"
  assumes sameBody: "beforeBody piece = afterBody piece"
    and redistributed: "beforePart piece \<noteq> afterPart piece"
  shows "\<not> (\<forall>m. beforeBody m = afterBody m \<longrightarrow> beforePart m = afterPart m)"
  using assms by metis

lemma speed_of_release_can_differ_while_fullness_is_equal:
  fixes wealthy poor :: "'person"
    and delay fullness :: "'person \<Rightarrow> nat"
  assumes speed: "delay wealthy \<noteq> delay poor"
    and release: "fullness wealthy = fullness poor"
  shows "\<not> (\<forall>p q. fullness p = fullness q \<longrightarrow> delay p = delay q)"
  using assms by metis

lemma hidden_equity_distinguishes_manifestation_from_divine_simplicity:
  fixes work :: "'work"
    and manifestMercy manifestEquity :: "'work \<Rightarrow> bool"
    and unity :: "bool"
  assumes simplicity: "unity"
    and clemency: "manifestMercy work"
    and hidden: "\<not> manifestEquity work"
  shows "unity \<and> \<not> (\<forall>w. manifestMercy w \<longrightarrow> manifestEquity w)"
  using assms by metis

lemma absence_of_examination_does_not_decide_final_destiny:
  fixes perfect condemned :: "'person"
    and examined reigns :: "'person \<Rightarrow> bool"
  assumes saint: "\<not> examined perfect \<and> reigns perfect"
    and loss: "\<not> examined condemned \<and> \<not> reigns condemned"
  shows "\<not> (\<forall>p. \<not> examined p \<longrightarrow> reigns p) \<and> \<not> (\<forall>p. \<not> examined p \<longrightarrow> \<not> reigns p)"
  using assms by metis

lemma the_judges_visible_humanity_need_not_confer_beatific_sight:
  fixes wicked :: "'person"
    and seesHumanity seesDivinity rejoices :: "'person \<Rightarrow> bool"
  assumes appears: "seesHumanity wicked"
    and grief: "\<not> rejoices wicked"
    and vision: "\<forall>p. seesDivinity p \<longrightarrow> rejoices p"
  shows "\<exists>p. seesHumanity p \<and> \<not> seesDivinity p"
  using assms by metis

lemma equal_objects_of_joy_need_not_equal_its_degree:
  fixes first second :: "'person"
    and enjoys :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> nat"
  assumes commonGoods: "\<forall>g. enjoys first g \<longleftrightarrow> enjoys second g"
    and unequal: "degree first \<noteq> degree second"
  shows "\<not> (\<forall>p q. (\<forall>g. enjoys p g \<longleftrightarrow> enjoys q g) \<longrightarrow> degree p = degree q)"
  using assms by metis

lemma continued_evil_will_after_death_does_not_accrue_new_demerit:
  fixes damned :: "'person"
    and evilWill wayfarer newDemerit :: "'person \<Rightarrow> bool"
  assumes willPersists: "evilWill damned"
    and afterDeath: "\<not> wayfarer damned"
    and timeOfMerit: "\<forall>p. newDemerit p \<longrightarrow> wayfarer p"
  shows "\<exists>p. evilWill p \<and> \<not> newDemerit p"
  using assms by metis

end
