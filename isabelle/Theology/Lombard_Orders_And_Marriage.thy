theory Lombard_Orders_And_Marriage
  imports Lombard_Conversion_And_Penance
begin

lemma loss_of_works_alone_does_not_establish_the_pauline_case:
  fixes builder :: "'person"
    and losesWorks hasFoundation savedThroughFire :: "'person \<Rightarrow> bool"
  assumes loss: "losesWorks builder"
    and noBase: "\<not> hasFoundation builder"
    and paul: "\<forall>p. savedThroughFire p \<longrightarrow> hasFoundation p"
  shows "\<exists>p. losesWorks p \<and> \<not> savedThroughFire p"
  using assms by metis

lemma greater_penalty_underdetermines_return_of_old_guilt:
  fixes returnView ingratitudeView :: "'reading"
    and increased oldGuiltReturns :: "'reading \<Rightarrow> bool"
  assumes first: "increased returnView \<and> oldGuiltReturns returnView"
    and second: "increased ingratitudeView \<and> \<not> oldGuiltReturns ingratitudeView"
  shows "\<not> (\<forall>r. increased r \<longrightarrow> oldGuiltReturns r) \<and> \<not> (\<forall>r. increased r \<longrightarrow> \<not> oldGuiltReturns r)"
  using assms by metis

lemma anointing_spiritual_relief_need_not_include_bodily_recovery:
  fixes sick :: "'person"
    and faithful expedient soulHealed bodyHealed :: "'person \<Rightarrow> bool"
  assumes devotion: "faithful sick"
    and condition: "\<not> expedient sick"
    and spiritual: "\<forall>p. faithful p \<longrightarrow> soulHealed p"
    and bodily: "\<forall>p. bodyHealed p \<longrightarrow> expedient p"
  shows "\<exists>p. soulHealed p \<and> \<not> bodyHealed p"
  using assms by metis

lemma cantor_is_an_office_outside_the_seven_named_orders:
  fixes cantor :: "'title"
    and office amongSeven :: "'title \<Rightarrow> bool"
  assumes sings: "office cantor"
    and enumeration: "\<not> amongSeven cantor"
  shows "\<not> (\<forall>t. office t \<longrightarrow> amongSeven t)"
  using assms by metis

lemma an_inseparable_benefit_cannot_be_conveyed_alone:
  fixes sale :: "'contract"
    and conveysBenefit conveysOffice :: "'contract \<Rightarrow> bool"
  assumes purchase: "conveysBenefit sale"
    and inseparable: "\<forall>c. conveysBenefit c \<longrightarrow> conveysOffice c"
  shows "\<not> (conveysBenefit sale \<and> \<not> conveysOffice sale)"
  using assms by metis

lemma two_nuptial_aspects_signify_distinct_unions:
  fixes consent consummation :: "'aspect"
    and charity incarnation :: "'union"
    and signifies :: "'aspect \<Rightarrow> 'union"
  assumes spiritual: "signifies consent = charity"
    and bodily: "signifies consummation = incarnation"
    and distinct: "charity \<noteq> incarnation"
  shows "signifies consent \<noteq> signifies consummation"
  using assms by metis

lemma shared_betrothal_name_does_not_decide_present_marriage:
  fixes future present :: "'case"
    and betrothed binding hasPresentConsent :: "'case \<Rightarrow> bool"
  assumes promise: "betrothed future \<and> \<not> hasPresentConsent future"
    and exchange: "betrothed present \<and> hasPresentConsent present"
    and necessary: "\<forall>c. binding c \<longrightarrow> hasPresentConsent c"
    and sufficient: "hasPresentConsent present \<longrightarrow> binding present"
  shows "(\<exists>c. betrothed c \<and> \<not> binding c) \<and> (\<exists>c. betrothed c \<and> binding c)"
  using assms by metis

lemma continent_marriage_excludes_a_universal_intent_to_intercourse:
  fixes holyFamily :: "'union"
    and marriage mutualContinence intendsIntercourse :: "'union \<Rightarrow> bool"
  assumes bond: "marriage holyFamily"
    and vow: "mutualContinence holyFamily"
    and continence: "\<forall>u. mutualContinence u \<longrightarrow> \<not> intendsIntercourse u"
  shows "\<not> (\<forall>u. marriage u \<longrightarrow> intendsIntercourse u)"
  using assms by metis

lemma subsequent_consent_does_not_ratify_the_initial_force_as_consent:
  fixes first later :: "'occasion"
    and coerced freeConsent formsBond :: "'occasion \<Rightarrow> bool"
  assumes force: "coerced first"
    and resistance: "\<forall>t. coerced t \<longrightarrow> \<not> freeConsent t"
    and necessity: "\<forall>t. formsBond t \<longrightarrow> freeConsent t"
    and laterConsent: "freeConsent later"
    and laterCapacity: "freeConsent later \<longrightarrow> formsBond later"
  shows "\<not> formsBond first \<and> formsBond later"
  using assms by metis

lemma consent_to_one_person_does_not_reach_a_substitute:
  fixes intended substituted :: "'person"
    and withinConsent :: "'person \<Rightarrow> bool"
  assumes intention: "withinConsent intended"
    and exclusive: "\<forall>p. withinConsent p \<longrightarrow> p = intended"
    and different: "substituted \<noteq> intended"
  shows "withinConsent intended \<and> \<not> withinConsent substituted"
  using assms by metis

end
