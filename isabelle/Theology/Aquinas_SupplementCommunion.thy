theory Aquinas_SupplementCommunion
  imports Aquinas_SupplementKeys
begin

lemma the_external_forum_requires_judicial_authority_beyond_parochial_order:
  fixes parishPriest :: "'e"
    and holdsOrder judgesExternally mayCensure :: "'e \<Rightarrow> bool"
  assumes "holdsOrder parishPriest"
      "\<not> judgesExternally parishPriest"
      "(\<forall> x. mayCensure x \<longrightarrow> judgesExternally x)"
  shows "holdsOrder parishPriest \<and> \<not> mayCensure parishPriest"
  using assms by blast

lemma external_jurisdiction_can_support_a_censure_by_a_nonpriest:
  fixes official :: "'e"
    and judicialAuthority priest mayCensure administersSacrament :: "'e \<Rightarrow> bool"
  assumes "judicialAuthority official"
      "\<not> priest official"
      "(\<forall> x. judicialAuthority x \<longrightarrow> mayCensure x)"
      "(\<forall> x. administersSacrament x \<longrightarrow> priest x)"
  shows "mayCensure official \<and> \<not> administersSacrament official"
  using assms by blast

lemma suspension_from_jurisdiction_blocks_the_jurisdictional_act:
  fixes official :: "'e"
    and suspended activeJurisdiction mayCensure :: "'e \<Rightarrow> bool"
  assumes "suspended official"
      "(\<forall> x. suspended x \<longrightarrow> \<not> activeJurisdiction x)"
      "(\<forall> x. mayCensure x \<longrightarrow> activeJurisdiction x)"
  shows "\<not> mayCensure official"
  using assms by blast

lemma a_judge_cannot_impose_a_censure_on_himself:
  fixes judges censures :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. censures x y \<longrightarrow> judges x y)"
      "(\<forall> x. \<not> judges x x)"
  shows "(\<forall> x. \<not> censures x x)"
  using assms by blast

lemma a_dissenting_member_blocks_an_indiscriminate_sentence:
  fixes member agreesWithFault liable :: "'e \<Rightarrow> bool"
  assumes "(\<exists> x. member x \<and> \<not> agreesWithFault x)"
      "(\<forall> x. liable x \<longrightarrow> agreesWithFault x)"
  shows "\<not> ((\<forall> x. member x \<longrightarrow> liable x))"
  using assms by blast

lemma distinct_grounds_can_support_distinct_censures:
  fixes first second :: "'e"
    and sentence :: "'e \<Rightarrow> 'f"
    and ground :: "'f \<Rightarrow> 'e"
  assumes "first \<noteq> second"
      "(\<forall> c. ground (sentence c) = c)"
  shows "sentence first \<noteq> sentence second"
  using assms by metis

lemma a_requirement_of_charity_can_supply_an_exception_for_necessary_aid:
  fixes caseMatter :: "'e"
    and urgentNeed owesAid permittedContact :: "'e \<Rightarrow> bool"
  assumes "urgentNeed caseMatter"
      "(\<forall> x. urgentNeed x \<longrightarrow> owesAid x)"
      "(\<forall> x. owesAid x \<longrightarrow> permittedContact x)"
  shows "permittedContact caseMatter"
  using assms by blast

lemma material_contact_is_distinguished_from_aiding_the_offense:
  fixes encounter :: "'e"
    and ordinaryContact assistsCrime includesAccomplices lesserCensure :: "'e \<Rightarrow> bool"
  assumes "ordinaryContact encounter"
      "\<not> assistsCrime encounter"
      "\<not> includesAccomplices encounter"
      "(\<forall> x. ordinaryContact x \<longrightarrow> \<not> assistsCrime x \<longrightarrow> \<not> includesAccomplices x \<longrightarrow> lesserCensure x)"
  shows "lesserCensure encounter"
  using assms by blast

lemma a_fleeting_contact_lacking_the_grave_conditions_is_not_mortal_under_the_favored_opinion:
  fixes word :: "'e"
    and assistsCrime sharesWorship contempt mortal :: "'e \<Rightarrow> bool"
  assumes "\<not> assistsCrime word \<and> \<not> sharesWorship word \<and> \<not> contempt word"
      "(\<forall> e. mortal e \<longrightarrow> assistsCrime e \<or> sharesWorship e \<or> contempt e)"
  shows "\<not> mortal word"
  using assms by blast

lemma a_judicial_censure_can_be_lifted_by_a_competent_superior:
  fixes judge superior :: "'e"
    and sentence :: "'f"
    and issued :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and presidesOver :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and competentToLift :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "issued judge sentence"
      "presidesOver superior judge"
      "(\<forall> x y c. presidesOver x y \<longrightarrow> issued y c \<longrightarrow> competentToLift x c)"
  shows "competentToLift superior sentence"
  using assms by blast

lemma lifting_an_externally_imposed_penalty_does_not_require_consent_in_the_same_way_as_pardon:
  fixes person :: "'e"
    and unwilling penaltyLifted guiltRemitted :: "'e \<Rightarrow> bool"
  assumes "unwilling person \<and> penaltyLifted person"
      "(\<forall> x. guiltRemitted x \<longrightarrow> \<not> unwilling x)"
  shows "penaltyLifted person \<and> \<not> guiltRemitted person"
  using assms by blast

lemma remission_of_one_independent_censure_need_not_remove_another:
  fixes first second :: "'e"
    and lifted remainsBound :: "'e \<Rightarrow> bool"
  assumes "lifted first"
      "\<not> lifted second"
      "(\<forall> c. \<not> lifted c \<longrightarrow> remainsBound c)"
  shows "lifted first \<and> remainsBound second"
  using assms by blast

lemma satisfaction_assigned_from_a_common_stock_can_be_credited_to_an_individual:
  fixes faithful :: "'e"
    and work :: "'f"
    and common :: "'f \<Rightarrow> bool"
    and assigned credited :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and debtReduced :: "'e \<Rightarrow> bool"
  assumes "common work"
      "assigned work faithful"
      "(\<forall> w x. common w \<longrightarrow> assigned w x \<longrightarrow> credited w x)"
      "(\<forall> w x. credited w x \<longrightarrow> debtReduced x)"
  shows "debtReduced faithful"
  using assms by blast

lemma the_declared_measure_of_an_indulgence_depends_on_authority_charity_and_cause:
  fixes grant :: "'e"
    and announced credited :: "'e \<Rightarrow> 'f"
    and authorized charitableRecipient piousCause effective :: "'e \<Rightarrow> bool"
  assumes "authorized grant"
      "charitableRecipient grant"
      "piousCause grant"
      "(\<forall> g. authorized g \<longrightarrow> charitableRecipient g \<longrightarrow> piousCause g \<longrightarrow> effective g)"
      "(\<forall> g. effective g \<longrightarrow> credited g = announced g)"
  shows "credited grant = announced grant"
  using assms by blast

lemma a_temporal_work_can_serve_a_spiritual_end_without_being_its_price:
  fixes aid :: "'e"
    and servesCommunity orderedToSpiritual permissibleCause priceOfGrace :: "'e \<Rightarrow> bool"
  assumes "servesCommunity aid"
      "(\<forall> x. servesCommunity x \<longrightarrow> orderedToSpiritual x)"
      "(\<forall> x. orderedToSpiritual x \<longrightarrow> permissibleCause x)"
      "\<not> priceOfGrace aid"
  shows "permissibleCause aid \<and> \<not> priceOfGrace aid"
  using assms by blast

lemma distribution_of_common_satisfaction_requires_public_authority:
  fixes assistant :: "'e"
    and ordained controlsCommonGrant mayGrant :: "'e \<Rightarrow> bool"
  assumes "ordained assistant"
      "\<not> controlsCommonGrant assistant"
      "(\<forall> x. mayGrant x \<longrightarrow> controlsCommonGrant x)"
  shows "ordained assistant \<and> \<not> mayGrant assistant"
  using assms by blast

lemma jurisdiction_can_ground_a_grant_without_sacramental_absolution:
  fixes delegate :: "'e"
    and authorized priest mayGrant mayAbsolve :: "'e \<Rightarrow> bool"
  assumes "authorized delegate"
      "\<not> priest delegate"
      "(\<forall> x. authorized x \<longrightarrow> mayGrant x)"
      "(\<forall> x. mayAbsolve x \<longrightarrow> priest x)"
  shows "mayGrant delegate \<and> \<not> mayAbsolve delegate"
  using assms by blast

lemma the_measure_of_a_delegated_grant_is_limited_by_its_commission:
  fixes grant :: "'e"
    and withinCommission exceedsCommission episcopallyAuthorized :: "'e \<Rightarrow> bool"
  assumes "exceedsCommission grant"
      "(\<forall> g. exceedsCommission g \<longrightarrow> \<not> withinCommission g)"
      "(\<forall> g. episcopallyAuthorized g \<longrightarrow> withinCommission g)"
  shows "\<not> episcopallyAuthorized grant"
  using assms by blast

lemma personal_merit_is_not_the_treasury_used_for_the_grant:
  fixes minister :: "'e"
    and retainsJurisdiction personallyHoly authorizedToApply :: "'e \<Rightarrow> bool"
  assumes "retainsJurisdiction minister"
      "\<not> personallyHoly minister"
      "(\<forall> x. retainsJurisdiction x \<longrightarrow> authorizedToApply x)"
  shows "authorizedToApply minister \<and> \<not> personallyHoly minister"
  using assms by blast

lemma unremitted_mortal_guilt_precludes_the_specified_remission_of_penalty:
  fixes penitent :: "'e"
    and mortalGuilt charity receivesIndulgence :: "'e \<Rightarrow> bool"
  assumes "mortalGuilt penitent"
      "(\<forall> x. mortalGuilt x \<longrightarrow> \<not> charity x)"
      "(\<forall> x. receivesIndulgence x \<longrightarrow> charity x)"
  shows "\<not> receivesIndulgence penitent"
  using assms by blast

lemma the_same_conditions_can_apply_to_religious_and_secular_recipients:
  fixes religious secular :: "'e"
    and charitable performsWork receives :: "'e \<Rightarrow> bool"
  assumes "charitable religious \<and> performsWork religious"
      "charitable secular \<and> performsWork secular"
      "(\<forall> x. charitable x \<longrightarrow> performsWork x \<longrightarrow> receives x)"
  shows "receives religious \<and> receives secular"
  using assms by blast

lemma nonperformance_defeats_a_conditioned_grant:
  fixes recipient :: "'e"
    and work :: "'f"
    and performs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and receives :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. receives x \<longrightarrow> performs x work)"
      "\<not> performs recipient work"
  shows "\<not> receives recipient"
  using assms by blast

lemma a_prelate_can_share_a_general_grant_without_being_its_sole_inducement:
  fixes prelate :: "'e"
    and includedInGeneralGrant meetsConditions receives personalInducement :: "'e \<Rightarrow> bool"
  assumes "includedInGeneralGrant prelate"
      "meetsConditions prelate"
      "(\<forall> x. includedInGeneralGrant x \<longrightarrow> meetsConditions x \<longrightarrow> receives x)"
      "\<not> personalInducement prelate"
  shows "receives prelate \<and> \<not> personalInducement prelate"
  using assms by blast

end
