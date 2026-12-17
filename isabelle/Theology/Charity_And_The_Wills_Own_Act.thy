theory Charity_And_The_Wills_Own_Act
  imports Charity_As_Friendship Moral_Voluntary Moral_Merit Lombard_Indwelling_Charity_Arguments
begin

lemma the_will_moved_by_the_spirit_to_love_still_has_an_interior_principle_and_a_known_end:
  fixes spirit love :: "'being"
    and god neighbor :: "'end"
    and changes created human interior merelyMoved :: "'being \<Rightarrow> bool"
    and causes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and lovesFor :: "'being \<Rightarrow> 'end \<Rightarrow> 'end \<Rightarrow> bool"
    and intends knows :: "'being \<Rightarrow> 'end \<Rightarrow> bool"
  assumes divineMotion: "causes spirit love"
    and motion: "changes love"
    and unchanging: "\<not> changes spirit"
    and creaturely: "\<forall>x. changes x \<longrightarrow> created x"
    and divine: "\<not> created spirit"
    and godForHimself: "lovesFor love god god"
    and neighborForGod: "lovesFor love neighbor god"
    and actOfWill: "human love"
    and voluntaryOrigin: "\<forall>a. human a \<longrightarrow> interior a"
    and ends: "\<forall>a. human a \<longrightarrow> (\<exists>z. intends a z)"
    and knowledge: "\<forall>a z. intends a z \<longrightarrow> knows a z"
    and passivity: "\<forall>a. merelyMoved a \<longrightarrow> \<not> interior a"
  shows "(causes spirit love \<and> created love \<and> spirit \<noteq> love) \<and> (interior love \<and> (\<exists>z. intends love z \<and> knows love z) \<and> \<not> merelyMoved love)"
proof -
 note movement = the_movement_toward_god_and_the_neighbor_is_created_without_identifying_its_divine_mover_with_that_movement[where spirit=spirit and act=love and god=god and neighbor=neighbor and changes=changes and created=created and causes=causes and lovesFor=lovesFor, OF divineMotion motion unchanging creaturely divine godForHimself neighborForGod]
 note voluntary = known_end_and_internal_origin[where human=human and internal=interior and intended=intends and known=knows and a=love, OF voluntaryOrigin ends knowledge actOfWill]
 show ?thesis using movement voluntary divineMotion passivity by blast
qed

lemma mere_instrumentality_in_loving_would_remove_the_freedom_on_which_merit_through_charity_depends:
  fixes love service :: "'act"
    and aPrinciple ableToRefrain mereInstrument freeLove directedByLove directedToGlory meritorious :: "'act \<Rightarrow> bool"
  assumes acted: "aPrinciple love"
    and instrument: "\<forall>a. mereInstrument a \<longrightarrow> \<not> ableToRefrain a"
    and freedom: "\<forall>a. freeLove a \<longrightarrow> ableToRefrain a"
    and command: "directedByLove service"
    and endOfLove: "\<forall>a. directedByLove a \<longrightarrow> directedToGlory a"
    and grace: "\<forall>a. directedByLove a \<longrightarrow> directedToGlory a \<longrightarrow> meritorious a"
    and root: "\<forall>a. directedByLove a \<longrightarrow> meritorious a \<longrightarrow> freeLove love"
  shows "(meritorious service \<and> freeLove love) \<and> (aPrinciple love \<and> ableToRefrain love \<and> \<not> mereInstrument love) \<and> (mereInstrument love \<longrightarrow> \<not> (\<exists>a. directedByLove a \<and> meritorious a))"
proof -
 note benefit = charity_orders_acts_of_other_virtues_to_the_merited_end[where commandedByCharity=directedByLove and directedToGlory=directedToGlory and meritorious=meritorious and act=service, OF command endOfLove grace]
 show ?thesis using benefit command acted instrument freedom root by blast
qed

lemma the_two_accounts_agree_about_the_divine_mover_and_differ_about_an_intervening_habit_for_love:
  fixes belief hope love :: "'act"
    and faithVirtue hopeVirtue :: "'virtue"
    and worked ready inward naturalSuffices :: "'act \<Rightarrow> bool"
    and throughMaster throughAquinas :: "'act \<Rightarrow> 'virtue \<Rightarrow> bool"
  assumes beliefWorked: "worked belief"
    and hopeWorked: "worked hope"
    and loveWorked: "worked love"
    and faith: "throughMaster belief faithVirtue"
    and expectation: "throughMaster hope hopeVirtue"
    and immediate: "\<forall>h. \<not> throughMaster love h"
    and eager: "ready love"
    and interior: "\<forall>a. ready a \<longrightarrow> inward a"
    and perfection: "\<forall>a. inward a \<longrightarrow> naturalSuffices a \<or> (\<exists>h. throughAquinas a h)"
    and aboveNature: "\<not> naturalSuffices love"
  shows "(worked belief \<and> worked hope \<and> worked love) \<and> (belief \<noteq> love \<and> hope \<noteq> love) \<and> (\<exists>h. throughAquinas love h \<and> \<not> throughMaster love h) \<and> \<not> (\<forall>a h. throughAquinas a h \<longleftrightarrow> throughMaster a h)"
proof -
 note masters = the_masters_examples_of_faith_and_hope_locate_the_dispute_about_charity_in_the_intervening_virtue[where belief=belief and hope=hope and love=love and faithVirtue=faithVirtue and hopeVirtue=hopeVirtue and worked=worked and through=throughMaster, OF beliefWorked hopeWorked loveWorked faith expectation immediate]
 note added = a_ready_supernatural_act_requires_an_intrinsic_inclination[where promptAndDelightful=ready and hasIntrinsicPrinciple=inward and naturalPowerSuffices=naturalSuffices and addedForm="\<lambda>a. \<exists>h. throughAquinas a h" and act=love, OF eager interior perfection aboveNature]
 show ?thesis using masters added immediate by blast
qed

end
