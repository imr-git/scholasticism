theory Lombard_Marital_Bond_And_Kinship
  imports Lombard_Orders_And_Marriage
begin

lemma bodily_separation_need_not_terminate_the_bond:
  fixes pair :: "'union"
    and apart marriedBothLive bondEndures :: "'union \<Rightarrow> bool"
  assumes apartByConsent: "apart pair"
    and life: "marriedBothLive pair"
    and bond: "\<forall>u. marriedBothLive u \<longrightarrow> bondEndures u"
  shows "\<exists>u. apart u \<and> bondEndures u"
  using assms by metis

lemma one_spouses_wish_does_not_establish_mutual_consent:
  fixes husbandWishes wifeWishes mayVow :: "bool"
  assumes husband: "husbandWishes"
    and wife: "\<not> wifeWishes"
    and jointConsent: "mayVow \<longrightarrow> husbandWishes \<and> wifeWishes"
  shows "husbandWishes \<and> \<not> mayVow"
  using assms by metis

lemma the_patriarchal_justification_depends_on_its_historical_ground:
  fixes earlier later :: "'age"
    and propagationDuty patriarchalGround :: "'age \<Rightarrow> bool"
  assumes earlierDuty: "propagationDuty earlier"
    and laterChange: "\<not> propagationDuty later"
    and ground: "\<forall>a. patriarchalGround a \<longrightarrow> propagationDuty a"
  shows "propagationDuty earlier \<and> \<not> patriarchalGround later"
  using assms by metis

lemma later_incapacity_can_coexist_with_an_existing_bond:
  fixes caseAtIllness :: "'case"
    and existing competent canContract :: "'case \<Rightarrow> bool"
  assumes priorBond: "existing caseAtIllness"
    and illness: "\<not> competent caseAtIllness"
    and requirement: "\<forall>c. canContract c \<longrightarrow> competent c"
  shows "\<exists>c. existing c \<and> \<not> canContract c"
  using assms by metis

lemma mutual_guilt_defeats_each_spouses_accusation_on_this_ground:
  fixes husband wife :: "'person"
    and guilty canDismissForAdultery :: "'person \<Rightarrow> bool"
  assumes husbandFault: "guilty husband"
    and wifeFault: "guilty wife"
    and equity: "\<forall>p. canDismissForAdultery p \<longrightarrow> \<not> guilty p"
  shows "\<not> canDismissForAdultery husband \<and> \<not> canDismissForAdultery wife"
  using assms by metis

lemma a_later_status_change_cannot_supply_an_original_error:
  fixes servileAtMarriage servileLater originalError :: "bool"
  assumes originalFreedom: "\<not> servileAtMarriage"
    and laterCondition: "servileLater"
    and error: "originalError \<longrightarrow> servileAtMarriage"
  shows "servileLater \<and> \<not> originalError"
  using assms by metis

lemma clerical_status_exceeds_the_major_order_impediment:
  fixes minorCleric :: "'person"
    and cleric major barredByOrder :: "'person \<Rightarrow> bool"
  assumes clergy: "cleric minorCleric"
    and grade: "\<not> major minorCleric"
    and listed: "\<forall>p. barredByOrder p \<longrightarrow> major p"
  shows "\<not> (\<forall>p. cleric p \<longrightarrow> barredByOrder p)"
  using assms by metis

lemma private_vow_breach_distinguishes_fault_from_dissolution:
  fixes privateVow :: "'case"
    and culpable stands mustDissolve :: "'case \<Rightarrow> bool"
  assumes breach: "culpable privateVow"
    and discipline: "stands privateVow"
    and incompatible: "\<forall>c. stands c \<longrightarrow> \<not> mustDissolve c"
  shows "\<not> (\<forall>c. culpable c \<longrightarrow> mustDissolve c)"
  using assms by metis

lemma willing_cohabitation_excludes_desertion_as_this_ground:
  fixes peaceful :: "'case"
    and willing desertsForFaith exceptionByDesertion :: "'case \<Rightarrow> bool"
  assumes offer: "willing peaceful"
    and opposition: "\<forall>c. willing c \<longrightarrow> \<not> desertsForFaith c"
    and qualification: "\<forall>c. exceptionByDesertion c \<longrightarrow> desertsForFaith c"
  shows "\<not> exceptionByDesertion peaceful"
  using assms by metis

lemma including_the_trunk_reindexes_the_sixth_degree_as_seventh:
  fixes exclusive inclusive :: "nat"
  assumes indexing: "inclusive = exclusive + 1"
    and last: "exclusive = 6"
  shows "inclusive = 7"
  using assms by linarith

end
