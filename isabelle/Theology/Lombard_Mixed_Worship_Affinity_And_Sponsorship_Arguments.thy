theory Lombard_Mixed_Worship_Affinity_And_Sponsorship_Arguments
  imports Lombard_Separated_Spouses_Status_And_Vows_Arguments
begin

lemma pauls_counsel_to_remain_supplies_a_witness_to_legitimate_marriage_before_conversion:
  fixes prior :: "'union"
    and beforeConversion counseled legitimate :: "'union \<Rightarrow> bool"
  assumes history: "beforeConversion prior"
    and apostle: "counseled prior"
    and criterion: "\<forall>u. counseled u \<longrightarrow> legitimate u"
  shows "\<exists>u. beforeConversion u \<and> legitimate u"
  using assms by metis

lemma peaceful_cohabitation_and_departure_after_ratification_exclude_remarriage_on_distinct_grounds:
  fixes peaceful ratifiedCase :: "'case"
    and willing deserts exception ratified mayRemarry :: "'case \<Rightarrow> bool"
  assumes offer: "willing peaceful"
    and opposition: "\<forall>c. willing c \<longrightarrow> \<not> deserts c"
    and qualification: "\<forall>c. exception c \<longrightarrow> deserts c"
    and formerBond: "ratified ratifiedCase"
    and departure: "deserts ratifiedCase"
    and indissoluble: "\<forall>c. ratified c \<longrightarrow> \<not> mayRemarry c"
  shows "\<not> exception peaceful \<and> deserts ratifiedCase \<and> \<not> mayRemarry ratifiedCase"
proof -
  have peace: "\<not> exception peaceful" by (rule willing_cohabitation_excludes_desertion_as_this_ground[OF offer opposition qualification])
  show ?thesis using peace departure formerBond indissoluble by blast
qed

lemma including_the_trunk_preserves_the_entire_interval_of_prohibited_degrees:
  fixes degree inclusive :: "nat"
  assumes indexing: "inclusive = degree + 1"
  shows "(degree \<le> 6 \<longleftrightarrow> inclusive \<le> 7) \<and> (degree = 6 \<longrightarrow> inclusive = 7)"
proof
  show "degree \<le> 6 \<longleftrightarrow> inclusive \<le> 7" using indexing by arith
  show "degree = 6 \<longrightarrow> inclusive = 7" using including_the_trunk_reindexes_the_sixth_degree_as_seventh[OF indexing] by blast
qed

lemma a_dispensation_for_recent_converts_does_not_generalize_to_every_community:
  fixes recent established :: "'community"
    and exempt governedByStrictRule :: "'community \<Rightarrow> bool"
  assumes concession: "exempt recent"
    and normal: "governedByStrictRule established"
    and incompatible: "\<forall>c. governedByStrictRule c \<longrightarrow> \<not> exempt c"
  shows "(\<exists>c. exempt c) \<and> \<not> (\<forall>c. exempt c)"
  using assms by metis

lemma the_example_of_a_special_dispensation_explains_why_penal_rigor_and_relaxation_can_coexist:
  fixes english stable exceptional ordinaryCase :: "'case"
    and bloodException strictBlood affinityException strictAffinity :: "'case \<Rightarrow> bool"
  assumes englishGrant: "bloodException english"
    and normalBlood: "strictBlood stable"
    and bloodRule: "\<forall>c. strictBlood c \<longrightarrow> \<not> bloodException c"
    and affinityGrant: "affinityException exceptional"
    and normalAffinity: "strictAffinity ordinaryCase"
    and affinityRule: "\<forall>c. strictAffinity c \<longrightarrow> \<not> affinityException c"
  shows "((\<exists>c. bloodException c) \<and> \<not> (\<forall>c. bloodException c)) \<and> ((\<exists>c. affinityException c) \<and> \<not> (\<forall>c. affinityException c))"
proof -
  have blood: "(\<exists>c. bloodException c) \<and> \<not> (\<forall>c. bloodException c)"
    by (rule a_dispensation_for_recent_converts_does_not_generalize_to_every_community[OF englishGrant normalBlood bloodRule])
  show ?thesis using blood affinityGrant normalAffinity affinityRule by blast
qed

lemma judicial_separation_requires_evidence_beyond_an_outsiders_unconfirmed_accusation:
  fixes accused :: "'case"
    and confessed swornKinship separateByJudgment :: "'case \<Rightarrow> bool"
  assumes noAdmission: "\<not> confessed accused"
    and noWitness: "\<not> swornKinship accused"
    and procedure: "\<forall>c. separateByJudgment c \<longrightarrow> confessed c \<or> swornKinship c"
  shows "\<not> separateByJudgment accused"
  using assms by metis

lemma a_sponsorship_acquired_after_marriage_cannot_supply_a_prior_spiritual_impediment:
  fixes existing :: "'case"
    and aroseLater presentBefore separableForPriorTie :: "'case \<Rightarrow> bool"
  assumes sequence: "aroseLater existing"
    and timeRule: "\<forall>c. aroseLater c \<longrightarrow> \<not> presentBefore c"
    and priorRequired: "\<forall>c. separableForPriorTie c \<longrightarrow> presentBefore c"
  shows "\<not> separableForPriorTie existing"
  using assms by metis

lemma renewed_widowhood_and_the_requirement_for_orders_address_distinct_questions:
  fixes widow :: "'person"
    and freeAfterDeath twiceMarried mayRemarry singleMarriage eligible :: "'person \<Rightarrow> bool"
  assumes death: "freeAfterDeath widow"
    and history: "twiceMarried widow"
    and pauline: "\<forall>p. freeAfterDeath p \<longrightarrow> mayRemarry p"
    and distinct: "\<forall>p. twiceMarried p \<longrightarrow> \<not> singleMarriage p"
    and signRule: "\<forall>p. eligible p \<longrightarrow> singleMarriage p"
  shows "\<not> (\<forall>p. twiceMarried p \<longrightarrow> \<not> mayRemarry p) \<and> \<not> eligible widow"
proof -
  have renewed: "\<not> (\<forall>p. twiceMarried p \<longrightarrow> \<not> mayRemarry p)" by (rule renewed_widowhood_defeats_a_two_marriage_ceiling[where widow=widow and freeAfterDeath=freeAfterDeath and previouslyMarriedTwice=twiceMarried and mayRemarry=mayRemarry, OF death history pauline])
  show ?thesis using renewed distinct signRule history by blast
qed

lemma the_reported_spiritual_sense_extends_from_idolatry_to_avarice_by_inclusion:
  fixes avarice :: "'vice"
    and idolatrous unfaithful spiritualFornication :: "'vice \<Rightarrow> bool"
  assumes identification: "idolatrous avarice"
    and infidelity: "\<forall>v. idolatrous v \<longrightarrow> unfaithful v"
    and reading: "\<forall>v. unfaithful v \<longrightarrow> spiritualFornication v"
  shows "spiritualFornication avarice"
  using assms by metis

lemma a_vulgar_kinship_name_does_not_establish_consanguinity:
  fixes inLaw :: "'relative"
    and calledKin sharesBlood :: "'relative \<Rightarrow> bool"
  assumes usage: "calledKin inLaw"
    and affinity: "\<not> sharesBlood inLaw"
  shows "\<not> (\<forall>r. calledKin r \<longrightarrow> sharesBlood r)"
  using assms by metis

lemma the_child_born_after_sponsorship_distinguishes_two_reported_scope_rules:
  fixes later :: "'child"
    and personallySponsored bornAfter allowedFirst allowedSecond :: "'child \<Rightarrow> bool"
  assumes notSponsored: "\<not> personallySponsored later"
    and subsequent: "bornAfter later"
    and limited: "\<forall>c. \<not> personallySponsored c \<longrightarrow> allowedFirst c"
    and wider: "\<forall>c. bornAfter c \<longrightarrow> \<not> allowedSecond c"
  shows "allowedFirst later \<and> \<not> allowedSecond later"
  using assms by metis

lemma neither_widowhood_nor_another_marriage_removes_affinity_under_gregorys_rule:
  fixes married widowed remarried :: "'stage"
    and affinity :: "'stage \<Rightarrow> bool"
    and directKinOfFirst :: "'stage \<Rightarrow> bool"
  assumes prior: "directKinOfFirst married"
    and oneFlesh: "\<forall>s. directKinOfFirst s \<longrightarrow> affinity s"
    and death: "affinity married \<longrightarrow> affinity widowed"
    and later: "affinity widowed \<longrightarrow> affinity remarried"
  shows "affinity married \<and> affinity widowed \<and> affinity remarried"
  using assms by metis

lemma spiritual_affinity_arising_through_ones_spouse_can_bar_a_subsequent_union:
  fixes husband wife sponsor :: "'person"
    and oneFlesh coSponsors mayMarry :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes spouses: "oneFlesh husband wife"
    and spiritual: "coSponsors wife sponsor"
    and extension: "\<forall>x y z. oneFlesh x y \<longrightarrow> coSponsors y z \<longrightarrow> coSponsors x z"
    and impediment: "\<forall>x y. coSponsors x y \<longrightarrow> \<not> mayMarry x y"
  shows "coSponsors husband sponsor \<and> \<not> mayMarry husband sponsor"
  using assms by metis

lemma a_bar_to_contracting_a_new_union_need_not_invalidate_every_existing_mixed_union:
  fixes prior proposed :: "'union"
    and mixed alreadyBound willingToDwell mayForm remains :: "'union \<Rightarrow> bool"
  assumes oldMixed: "mixed prior"
    and existing: "alreadyBound prior"
    and peace: "willingToDwell prior"
    and pauline: "\<forall>u. mixed u \<longrightarrow> alreadyBound u \<longrightarrow> willingToDwell u \<longrightarrow> remains u"
    and newMixed: "mixed proposed"
    and proposal: "\<not> alreadyBound proposed"
    and bar: "\<forall>u. mixed u \<longrightarrow> \<not> alreadyBound u \<longrightarrow> \<not> mayForm u"
  shows "remains prior \<and> \<not> mayForm proposed \<and> prior \<noteq> proposed"
  using assms by metis

lemma an_unratified_union_abandoned_on_account_of_faith_differs_from_a_union_confirmed_by_both_conversions:
  fixes deserted converted :: "'union"
    and repudiatedForFaith bothBelieve ratified freeToRemarry :: "'union \<Rightarrow> bool"
  assumes desertion: "repudiatedForFaith deserted"
    and unconfirmed: "\<not> ratified deserted"
    and pauline: "\<forall>u. repudiatedForFaith u \<longrightarrow> \<not> ratified u \<longrightarrow> freeToRemarry u"
    and conversion: "bothBelieve converted"
    and confirming: "\<forall>u. bothBelieve u \<longrightarrow> ratified u"
  shows "freeToRemarry deserted \<and> ratified converted \<and> deserted \<noteq> converted"
  using assms by metis

lemma ezras_separations_and_pauls_counsel_concern_different_histories_and_different_effects_on_worship:
  fixes ezra paul :: "'union"
    and mixedInitially prohibitedAtFormation formedBeforeConversion spouseWilling counseledStay :: "'union \<Rightarrow> bool"
  assumes first: "mixedInitially ezra"
    and prohibition: "\<forall>u. mixedInitially u \<longrightarrow> prohibitedAtFormation u"
    and prior: "formedBeforeConversion paul \<and> \<not> mixedInitially paul"
    and peace: "spouseWilling paul"
    and charity: "\<forall>u. formedBeforeConversion u \<longrightarrow> spouseWilling u \<longrightarrow> counseledStay u"
  shows "(prohibitedAtFormation ezra \<and> counseledStay paul) \<and> ezra \<noteq> paul"
  using assms by metis

lemma charitable_counsel_to_remain_does_not_remove_the_liberty_to_depart_in_the_specified_pauline_case:
  fixes converted :: "'union"
    and mayDepart mayStay benefitPossible counseledStay mustStay :: "'union \<Rightarrow> bool"
  assumes liberty: "mayDepart converted"
    and cohabitation: "mayStay converted"
    and hope: "benefitPossible converted"
    and charity: "\<forall>u. mayStay u \<longrightarrow> benefitPossible u \<longrightarrow> counseledStay u"
    and precept: "\<forall>u. mustStay u \<longrightarrow> \<not> mayDepart u"
  shows "(counseledStay converted \<and> \<not> mustStay converted) \<and> \<not> (\<forall>u. counseledStay u \<longrightarrow> mustStay u)"
  using assms by metis

lemma avarice_falls_under_the_proposed_spiritual_reading_but_the_counsel_of_peaceful_cohabitation_retains_its_qualification:
  fixes avarice :: "'vice"
    and idolatrous unfaithful spiritualFornication :: "'vice \<Rightarrow> bool"
    and conditionalUnion :: "'union"
    and demandsOffense ableToDwellInPeace :: "'union \<Rightarrow> bool"
  assumes identification: "idolatrous avarice"
    and infidelity: "\<forall>v. idolatrous v \<longrightarrow> unfaithful v"
    and reading: "\<forall>v. unfaithful v \<longrightarrow> spiritualFornication v"
    and condition: "demandsOffense conditionalUnion"
    and peace: "\<forall>u. ableToDwellInPeace u \<longrightarrow> \<not> demandsOffense u"
  shows "spiritualFornication avarice \<and> \<not> ableToDwellInPeace conditionalUnion"
proof -
 have interpreted: "spiritualFornication avarice"
  by (rule the_reported_spiritual_sense_extends_from_idolatry_to_avarice_by_inclusion[where avarice=avarice and idolatrous=idolatrous and unfaithful=unfaithful and spiritualFornication=spiritualFornication, OF identification infidelity reading])
 show ?thesis using interpreted peace condition by blast
qed

lemma baptismal_remission_of_faults_does_not_itself_discharge_an_existing_marital_bond:
  fixes caseInView :: "'union"
    and baptized forgiven priorBond persists mayRemarry :: "'union \<Rightarrow> bool"
  assumes converted: "baptized caseInView"
    and marriage: "priorBond caseInView"
    and remission: "\<forall>u. baptized u \<longrightarrow> forgiven u"
    and continuity: "\<forall>u. baptized u \<longrightarrow> priorBond u \<longrightarrow> persists u"
    and exclusion: "\<forall>u. persists u \<longrightarrow> \<not> mayRemarry u"
  shows "(forgiven caseInView \<and> persists caseInView) \<and> \<not> mayRemarry caseInView"
  using assms by metis

lemma the_dissolubility_of_one_kind_of_marriage_does_not_settle_the_objection_to_its_legitimacy:
  fixes prior :: "'union"
    and beforeConversion counseled legitimate ratified :: "'union \<Rightarrow> bool"
  assumes history: "beforeConversion prior"
    and apostle: "counseled prior"
    and criterion: "\<forall>u. counseled u \<longrightarrow> legitimate u"
    and unratified: "\<not> ratified prior"
  shows "(legitimate prior \<and> \<not> ratified prior) \<and> (\<exists>u. beforeConversion u \<and> legitimate u) \<and> \<not> (\<forall>u. legitimate u \<longrightarrow> ratified u)"
proof -
 have witness: "\<exists>u. beforeConversion u \<and> legitimate u"
  by (rule pauls_counsel_to_remain_supplies_a_witness_to_legitimate_marriage_before_conversion[where prior=prior and beforeConversion=beforeConversion and counseled=counseled and legitimate=legitimate, OF history apostle criterion])
 show ?thesis using witness criterion apostle unratified by blast
qed

lemma either_reading_of_romans_can_separate_an_acts_object_from_the_defect_ascribed_to_its_agents_conscience_or_end:
  fixes action :: "'act"
    and againstConscience lacksDueEnd deficientMode unlawfulObject :: "'act \<Rightarrow> bool"
  assumes readings: "againstConscience action \<or> lacksDueEnd action"
    and conscience: "\<forall>a. againstConscience a \<longrightarrow> deficientMode a"
    and finality: "\<forall>a. lacksDueEnd a \<longrightarrow> deficientMode a"
    and object: "\<not> unlawfulObject action"
  shows "deficientMode action \<and> \<not> (\<forall>a. deficientMode a \<longrightarrow> unlawfulObject a)"
  using assms by metis

datatype collateral_generation =
    Sibling_Trunk
  | Descendants collateral_generation

fun degree_excluding_sibling_trunk :: "collateral_generation \<Rightarrow> nat" where
  "degree_excluding_sibling_trunk Sibling_Trunk = 0"
| "degree_excluding_sibling_trunk (Descendants parents) = degree_excluding_sibling_trunk parents + 1"

fun degree_including_sibling_trunk :: "collateral_generation \<Rightarrow> nat" where
  "degree_including_sibling_trunk Sibling_Trunk = 1"
| "degree_including_sibling_trunk (Descendants parents) = degree_including_sibling_trunk parents + 1"

lemma including_the_sibling_trunk_adds_one_at_each_descent:
  "degree_including_sibling_trunk line = degree_excluding_sibling_trunk line + 1"
  by (induction line) simp_all

lemma the_prohibited_intervals_agree_for_every_successively_generated_collateral_line:
  "(degree_excluding_sibling_trunk line \<le> 6 \<longleftrightarrow> degree_including_sibling_trunk line \<le> 7) \<and>
   (degree_excluding_sibling_trunk line = 6 \<longrightarrow> degree_including_sibling_trunk line = 7)"
  by (rule including_the_trunk_preserves_the_entire_interval_of_prohibited_degrees
      [OF including_the_sibling_trunk_adds_one_at_each_descent])

lemma isidores_six_ages_and_the_seven_day_interpretation_supply_analogies_for_two_numberings_of_the_same_limit:
  fixes exclusive inclusive :: "nat"
  assumes indexing: "inclusive = exclusive + 1"
    and last: "exclusive = 6"
  shows "exclusive = 6 \<and> inclusive = 7 \<and> (exclusive \<le> 6 \<longleftrightarrow> inclusive \<le> 7)"
proof -
 have agreement: "(exclusive \<le> 6 \<longleftrightarrow> inclusive \<le> 7) \<and> (exclusive = 6 \<longrightarrow> inclusive = 7)"
  by (rule including_the_trunk_preserves_the_entire_interval_of_prohibited_degrees[where degree=exclusive and inclusive=inclusive, OF indexing])
 show ?thesis using agreement last by blast
qed

lemma gregorys_earlier_concession_to_recent_converts_does_not_determine_the_rule_after_the_same_community_is_established:
  fixes first established :: "'stage"
    and recent granted underOrdinaryRule :: "'stage \<Rightarrow> bool"
  assumes initial: "recent first"
    and pastoral: "\<forall>s. recent s \<longrightarrow> granted s"
    and later: "underOrdinaryRule established"
    and limit: "\<forall>s. underOrdinaryRule s \<longrightarrow> \<not> granted s"
  shows "(granted first \<and> \<not> granted established) \<and> \<not> (\<forall>s. granted s)"
proof -
 have grant: "granted first" using initial pastoral by blast
 have scope: "(\<exists>c. granted c) \<and> \<not> (\<forall>c. granted c)"
  by (rule a_dispensation_for_recent_converts_does_not_generalize_to_every_community[where recent=first and established=established and exempt=granted and governedByStrictRule=underOrdinaryRule, OF grant later limit])
 show ?thesis using scope grant later limit by blast
qed

lemma the_one_flesh_affinity_rule_assigns_the_spouses_relatives_the_corresponding_degrees_without_making_them_blood_relatives:
  fixes sister nephew nieceDescendant :: "'person"
    and bloodDegreeBySpouse affinityDegree :: "'person \<Rightarrow> nat"
  assumes transfer: "\<forall>p. affinityDegree p = bloodDegreeBySpouse p"
    and sibling: "bloodDegreeBySpouse sister = 1"
    and child: "bloodDegreeBySpouse nephew = 2"
    and grandchild: "bloodDegreeBySpouse nieceDescendant = 3"
  shows "affinityDegree sister = 1 \<and> affinityDegree nephew = 2 \<and> affinityDegree nieceDescendant = 3"
  using assms by metis

lemma permission_to_form_a_fifth_degree_union_and_toleration_of_an_existing_fourth_degree_union_are_different_dispositions:
  fixes proposedFifth existingFourth proposedThird :: "'stage"
    and number :: "'stage \<Rightarrow> nat"
    and contracted mayContract remains :: "'stage \<Rightarrow> bool"
  assumes fifth: "number proposedFifth = 5"
    and fourth: "number existingFourth = 4 \<and> contracted existingFourth"
    and third: "number proposedThird = 3"
    and formation: "\<forall>s. number s = 5 \<longrightarrow> mayContract s"
    and retention: "\<forall>s. number s = 4 \<longrightarrow> contracted s \<longrightarrow> remains s"
    and bar: "\<forall>s. number s = 3 \<longrightarrow> \<not> mayContract s"
  shows "mayContract proposedFifth \<and> remains existingFourth \<and> \<not> mayContract proposedThird"
  using assms by metis

lemma the_child_of_the_second_marriage_is_related_to_the_first_husbands_kin_through_the_mother_in_the_cited_account:
  fixes married widowed remarried :: "'stage"
    and affinity directKinOfFirst childRelated :: "'stage \<Rightarrow> bool"
  assumes prior: "directKinOfFirst married"
    and oneFlesh: "\<forall>s. directKinOfFirst s \<longrightarrow> affinity s"
    and death: "affinity married \<longrightarrow> affinity widowed"
    and later: "affinity widowed \<longrightarrow> affinity remarried"
    and maternalLink: "\<forall>s. affinity s \<longrightarrow> childRelated s"
  shows "affinity remarried \<and> childRelated remarried"
proof -
 have stages: "affinity married \<and> affinity widowed \<and> affinity remarried"
  by (rule neither_widowhood_nor_another_marriage_removes_affinity_under_gregorys_rule[where married=married and widowed=widowed and remarried=remarried and affinity=affinity and directKinOfFirst=directKinOfFirst, OF prior oneFlesh death later])
 show ?thesis using stages maternalLink by blast
qed

lemma an_ecclesially_celebrated_good_faith_union_and_the_legitimacy_of_its_children_can_be_affirmed_under_the_school_that_denies_a_true_marriage:
  fixes caseInView :: "'union"
    and eligible trueMarriage goodFaith publicRite putative childrenLegitimate :: "'union \<Rightarrow> bool"
  assumes impediment: "\<not> eligible caseInView"
    and necessary: "\<forall>u. trueMarriage u \<longrightarrow> eligible u"
    and faith: "goodFaith caseInView"
    and rite: "publicRite caseInView"
    and recognition: "\<forall>u. goodFaith u \<longrightarrow> publicRite u \<longrightarrow> putative u"
    and children: "\<forall>u. putative u \<longrightarrow> childrenLegitimate u"
  shows "(\<not> trueMarriage caseInView \<and> putative caseInView) \<and> childrenLegitimate caseInView"
  using assms by metis

lemma urban_distinguishes_proof_by_recognized_witnesses_admission_and_inquiry_when_close_relatives_are_missing:
  fixes caseInView :: "'case"
    and partyAdmission swornKin reputableInformedElders missingKin authorizedFinding :: "'case \<Rightarrow> bool"
  assumes alternatives: "partyAdmission caseInView \<or> swornKin caseInView \<or> (missingKin caseInView \<and> reputableInformedElders caseInView)"
    and admission: "\<forall>c. partyAdmission c \<longrightarrow> authorizedFinding c"
    and kinRule: "\<forall>c. swornKin c \<longrightarrow> authorizedFinding c"
    and substitution: "\<forall>c. missingKin c \<longrightarrow> reputableInformedElders c \<longrightarrow> authorizedFinding c"
  shows "authorizedFinding caseInView"
  using assms by metis

lemma different_rites_can_ground_spiritual_parenthood_without_requiring_descent_by_blood:
  fixes priest sponsor penitent child :: "'person"
    and receivesPenance sponsors parent spirituallyBarred :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes confession: "receivesPenance priest penitent"
    and washing: "sponsors sponsor child"
    and penitential: "\<forall>a b. receivesPenance a b \<longrightarrow> parent a b"
    and baptismal: "\<forall>a b. sponsors a b \<longrightarrow> parent a b"
    and rule: "\<forall>a b. parent a b \<longrightarrow> spirituallyBarred a b"
  shows "(parent priest penitent \<and> spirituallyBarred priest penitent) \<and> (parent sponsor child \<and> spirituallyBarred sponsor child)"
  using assms by metis

lemma a_fraudulent_attempt_to_break_a_marriage_and_emergency_baptism_by_a_parent_leave_the_prior_bond_for_different_reasons:
  fixes fraud urgency :: "'case"
    and laterTie priorTie maySeparate deliberate emergency noPriest culpable permittedBaptism :: "'case \<Rightarrow> bool"
  assumes first: "laterTie fraud \<and> deliberate fraud"
    and second: "laterTie urgency \<and> emergency urgency \<and> noPriest urgency"
    and sequence: "\<forall>c. laterTie c \<longrightarrow> \<not> priorTie c"
    and required: "\<forall>c. maySeparate c \<longrightarrow> priorTie c"
    and wrongdoing: "\<forall>c. deliberate c \<longrightarrow> culpable c"
    and necessity: "\<forall>c. emergency c \<longrightarrow> noPriest c \<longrightarrow> permittedBaptism c"
  shows "(\<not> maySeparate fraud \<and> culpable fraud) \<and> (\<not> maySeparate urgency \<and> permittedBaptism urgency)"
proof -
 have firstLater: "laterTie fraud" and secondLater: "laterTie urgency" using first second by auto
 have a: "\<not> maySeparate fraud"
  by (rule a_sponsorship_acquired_after_marriage_cannot_supply_a_prior_spiritual_impediment[where existing=fraud and aroseLater=laterTie and presentBefore=priorTie and separableForPriorTie=maySeparate, OF firstLater sequence required])
 have b: "\<not> maySeparate urgency"
  by (rule a_sponsorship_acquired_after_marriage_cannot_supply_a_prior_spiritual_impediment[where existing=urgency and aroseLater=laterTie and presentBefore=priorTie and separableForPriorTie=maySeparate, OF secondLater sequence required])
 show ?thesis using a b first second wrongdoing necessity by blast
qed

lemma the_adoption_comparison_supports_a_spiritual_impediment_while_the_authors_disagree_about_which_children_it_reaches:
  fixes adopted sacramental :: "'pair"
    and adoptive spiritual protectedRelation barred :: "'pair \<Rightarrow> bool"
  assumes first: "adoptive adopted"
    and second: "spiritual sacramental"
    and law: "\<forall>p. adoptive p \<longrightarrow> protectedRelation p"
    and greater: "\<forall>p. protectedRelation adopted \<longrightarrow> spiritual p \<longrightarrow> protectedRelation p"
    and effect: "\<forall>p. protectedRelation p \<longrightarrow> barred p"
  shows "barred adopted \<and> barred sacramental"
  using assms by metis

lemma the_contact_required_by_lombards_reading_distinguishes_nicholass_case_from_a_widow_to_whom_the_relation_did_not_extend:
  fixes withContact withoutContact :: "'case"
    and subsequentContact spiritualLink barredOnLink :: "'case \<Rightarrow> bool"
  assumes first: "subsequentContact withContact"
    and second: "\<not> subsequentContact withoutContact"
    and transmission: "\<forall>c. subsequentContact c \<longrightarrow> spiritualLink c"
    and condition: "\<forall>c. spiritualLink c \<longrightarrow> subsequentContact c"
    and impediment: "\<forall>c. barredOnLink c \<longleftrightarrow> spiritualLink c"
  shows "(spiritualLink withContact \<and> barredOnLink withContact) \<and> \<not> barredOnLink withoutContact"
  using assms by metis

lemma the_absence_of_an_earlier_prohibition_does_not_exclude_a_new_precaution_for_joint_sponsorship:
  fixes former later :: "'stage"
    and knownProhibition precaution enactedRestriction :: "'stage \<Rightarrow> bool"
  assumes source: "\<not> knownProhibition former"
    and purpose: "precaution later"
    and decree: "\<forall>t. precaution t \<longrightarrow> enactedRestriction t"
  shows "\<not> knownProhibition former \<and> enactedRestriction later"
  using assms by metis

lemma pauls_widowhood_condition_supplies_no_numerical_ceiling_on_a_further_marriage:
  fixes widow :: "'person"
    and priorMarriages :: "'person \<Rightarrow> nat"
    and allegedCap :: "nat"
    and freeAtDeath mayMarry :: "'person \<Rightarrow> bool"
  assumes widowhood: "freeAtDeath widow"
    and number: "allegedCap \<le> priorMarriages widow"
    and pauline: "\<forall>p. freeAtDeath p \<longrightarrow> mayMarry p"
  shows "mayMarry widow \<and> \<not> (\<forall>p. allegedCap \<le> priorMarriages p \<longrightarrow> \<not> mayMarry p)"
  using assms by metis

lemma the_councils_restriction_on_the_priests_participation_can_be_interpreted_without_a_universal_charge_against_second_marriage:
  fixes suspected signCase lawful :: "'case"
    and priorPlot bearsSignLimit restrained secondMarriage culpable :: "'case \<Rightarrow> bool"
  assumes first: "priorPlot suspected"
    and second: "bearsSignLimit signCase"
    and warning: "\<forall>c. priorPlot c \<longrightarrow> restrained c"
    and symbol: "\<forall>c. bearsSignLimit c \<longrightarrow> restrained c"
    and allowed: "secondMarriage lawful \<and> \<not> culpable lawful"
  shows "(restrained suspected \<and> restrained signCase) \<and> \<not> (\<forall>c. secondMarriage c \<longrightarrow> culpable c)"
  using assms by metis

lemma a_legitimate_marriage_before_conversion_falls_outside_the_earlier_description_restricted_to_the_faithful:
  fixes christian prior :: "'union"
    and described eligible faithful beforeConversion counseled legitimate ratified :: "'union \<Rightarrow> bool"
    and bothLive bond admitsAnother :: "'union \<Rightarrow> 'time \<Rightarrow> bool"
  assumes included: "described christian"
    and scope: "\<forall>u. described u \<longrightarrow> eligible u \<and> faithful u"
    and duration: "\<forall>u t. described u \<longrightarrow> bothLive u t \<longrightarrow> bond u t"
    and exclusive: "\<forall>u t. bond u t \<longrightarrow> \<not> admitsAnother u t"
    and unbelieving: "\<not> faithful prior"
    and history: "beforeConversion prior"
    and apostle: "counseled prior"
    and criterion: "\<forall>u. counseled u \<longrightarrow> legitimate u"
    and assurance: "\<forall>u. ratified u \<longrightarrow> faithful u"
  shows "(legitimate prior \<and> \<not> ratified prior \<and> \<not> described prior) \<and> (\<forall>t. bothLive christian t \<longrightarrow> bond christian t \<and> \<not> admitsAnother christian t) \<and> \<not> (\<forall>u. legitimate u \<longrightarrow> described u)"
proof -
  have earlier: "(eligible christian \<and> faithful christian) \<and> (\<forall>t. bothLive christian t \<longrightarrow> bond christian t \<and> \<not> admitsAnother christian t) \<and> \<not> described prior"
    by (rule the_definition_by_indivisible_life_entails_exclusivity_within_its_stated_scope[where within=christian and beyond=prior and described=described and eligible=eligible and faithful=faithful and bothLive=bothLive and bond=bond and admitsAnother=admitsAnother, OF included scope duration exclusive unbelieving])
  have nr: "\<not> ratified prior" using unbelieving assurance by blast
  have reply: "(legitimate prior \<and> \<not> ratified prior) \<and> (\<exists>u. beforeConversion u \<and> legitimate u) \<and> \<not> (\<forall>u. legitimate u \<longrightarrow> ratified u)"
    by (rule the_dissolubility_of_one_kind_of_marriage_does_not_settle_the_objection_to_its_legitimacy[where prior=prior and beforeConversion=beforeConversion and counseled=counseled and legitimate=legitimate and ratified=ratified, OF history apostle criterion nr])
  show ?thesis using earlier reply by blast
qed

lemma the_marriage_called_legitimate_in_augustines_desertion_case_precedes_the_justification_of_separation:
  fixes refusal peace :: "'union"
    and legitimate previouslyUnbelieving counseled refusesForFaith blamelessSeparation :: "'union \<Rightarrow> bool"
  assumes named: "legitimate refusal"
    and cause: "refusesForFaith refusal"
    and ruleOfDeparture: "\<forall>u. refusesForFaith u \<longrightarrow> blamelessSeparation u"
    and history: "previouslyUnbelieving peace"
    and advice: "counseled peace"
    and criterion: "\<forall>u. counseled u \<longrightarrow> legitimate u"
  shows "(legitimate refusal \<and> blamelessSeparation refusal) \<and> (\<exists>u. previouslyUnbelieving u \<and> legitimate u) \<and> \<not> (\<forall>u. blamelessSeparation u \<longrightarrow> \<not> legitimate u)"
proof -
  have prior: "\<exists>u. previouslyUnbelieving u \<and> legitimate u"
    by (rule pauls_counsel_to_remain_supplies_a_witness_to_legitimate_marriage_before_conversion[where prior=peace and beforeConversion=previouslyUnbelieving and counseled=counseled and legitimate=legitimate, OF history advice criterion])
  show ?thesis using named cause ruleOfDeparture prior by blast
qed

lemma the_shared_faith_rule_for_entering_a_marriage_cannot_settle_the_status_of_a_couple_already_married_before_conversion:
  fixes prior proposed :: "'union"
    and mixed alreadyBound willing mayForm remains :: "'union \<Rightarrow> bool"
  assumes oldMixed: "mixed prior"
    and bound: "alreadyBound prior"
    and peace: "willing prior"
    and pauline: "\<forall>u. mixed u \<longrightarrow> alreadyBound u \<longrightarrow> willing u \<longrightarrow> remains u"
    and newMixed: "mixed proposed"
    and proposal: "\<not> alreadyBound proposed"
    and bar: "\<forall>u. mixed u \<longrightarrow> \<not> alreadyBound u \<longrightarrow> \<not> mayForm u"
  shows "(\<not> mayForm proposed \<and> remains prior) \<and> \<not> (\<forall>u. mixed u \<longrightarrow> \<not> remains u) \<and> prior \<noteq> proposed"
proof -
 note stages = a_bar_to_contracting_a_new_union_need_not_invalidate_every_existing_mixed_union[where prior=prior and proposed=proposed and mixed=mixed and alreadyBound=alreadyBound and willingToDwell=willing and mayForm=mayForm and remains=remains, OF oldMixed bound peace pauline newMixed proposal bar]
 show ?thesis using stages oldMixed by blast
qed

lemma the_reported_authority_for_a_rule_of_marriage_and_an_explicit_new_testament_command_are_distinct_claims_in_augustines_two_accounts:
  fixes formation :: "'rule"
    and censured explicitNewTestament :: "'rule \<Rightarrow> bool"
  assumes cyprian: "censured formation"
    and earlier: "\<not> explicitNewTestament formation"
  shows "(censured formation \<and> \<not> explicitNewTestament formation) \<and> \<not> (\<forall>p. censured p \<longrightarrow> explicitNewTestament p)"
  using assms by metis

lemma the_possibility_of_gaining_an_unbelieving_spouse_by_remaining_does_not_make_the_eventual_conversion_a_condition_of_the_marriages_present_good:
  fixes believer partner formerConvert :: "'person"
    and faithful temple pureInBody :: "'person \<Rightarrow> bool"
    and married benefits :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "faithful believer"
    and other: "\<not> faithful partner"
    and bond: "married believer partner"
    and templeRule: "\<forall>p. faithful p \<longrightarrow> temple p"
    and holiness: "\<forall>p. temple p \<longrightarrow> pureInBody p"
    and apostle: "\<forall>p q. married p q \<longrightarrow> faithful p \<longrightarrow> \<not> faithful q \<longrightarrow> benefits p q"
    and earlierConversion: "faithful formerConvert"
  shows "(benefits believer partner \<and> pureInBody believer) \<and> (\<exists>future::'person \<Rightarrow> bool. (\<forall>p. faithful p \<longrightarrow> future p) \<and> future formerConvert \<and> future partner) \<and> (\<exists>future::'person \<Rightarrow> bool. (\<forall>p. faithful p \<longrightarrow> future p) \<and> future formerConvert \<and> \<not> future partner)"
proof -
 note present = the_unbelief_of_the_other_spouse_does_not_defile_the_faithful_spouses_body_merely_by_their_marriage[where believer=believer and partner=partner and faithful=faithful and temple=temple and pureInBody=pureInBody and married=married and benefits=benefits, OF first other bond templeRule holiness apostle]
 have yes: "\<exists>future. (\<forall>p. faithful p \<longrightarrow> future p) \<and> future formerConvert \<and> future partner"
   apply (rule exI[where x="\<lambda>p. faithful p \<or> p = partner"]) using earlierConversion by auto
 have unknown: "\<exists>future. (\<forall>p. faithful p \<longrightarrow> future p) \<and> future formerConvert \<and> \<not> future partner"
   apply (rule exI[where x=faithful]) using earlierConversion other by auto
 show ?thesis using present yes unknown by blast
qed

lemma the_canon_on_recognized_affinity_reaches_a_prohibited_union_after_the_attempt_while_requiring_no_separation_before_it:
  fixes attempted awaiting :: "'pair"
    and recognized contracted barred separate :: "'pair \<Rightarrow> bool"
  assumes ties: "recognized attempted \<and> recognized awaiting"
    and first: "contracted attempted"
    and second: "\<not> contracted awaiting"
    and prohibition: "\<forall>p. recognized p \<longrightarrow> barred p"
    and sanction: "\<forall>p. barred p \<longrightarrow> contracted p \<longrightarrow> separate p"
    and existing: "\<forall>p. separate p \<longrightarrow> contracted p"
  shows "(barred attempted \<and> separate attempted) \<and> (barred awaiting \<and> \<not> separate awaiting) \<and> \<not> (\<forall>p. barred p \<longrightarrow> separate p)"
  using assms by metis

lemma a_fixed_degree_and_a_recognized_relationship_supply_different_evidence_for_the_canonical_prohibition:
  fixes forgotten :: "'case"
    and degree :: "'case \<Rightarrow> nat"
    and remembered barred :: "'case \<Rightarrow> bool"
  assumes within: "degree forgotten \<le> 7"
    and unremembered: "\<not> remembered forgotten"
    and numberRule: "\<forall>x. degree x \<le> 7 \<longrightarrow> barred x"
  shows "(barred forgotten \<and> \<not> remembered forgotten) \<and> \<not> (\<forall>x. barred x \<longrightarrow> remembered x) \<and> \<not> (\<forall>x. degree x \<le> 7 \<longrightarrow> remembered x)"
  using assms by metis

lemma a_change_from_the_seventh_to_the_fourth_degree_is_not_the_masters_one_place_change_of_numbering:
  fixes degree fifth :: "nat"
  assumes fifthDegree: "fifth = 5"
  shows "(degree \<le> 6 \<longleftrightarrow> degree + 1 \<le> 7) \<and> (fifth \<le> 7 \<and> \<not> fifth \<le> 4)"
proof -
 note shift = including_the_trunk_preserves_the_entire_interval_of_prohibited_degrees[where degree=degree and inclusive="degree+1", OF refl]
 show ?thesis using shift fifthDegree by auto
qed

lemma the_third_and_fourth_and_the_fourth_and_fifth_share_one_explicitly_named_generation_only:
  fixes degree :: "nat"
  shows "((degree = 3 \<or> degree = 4) \<and> (degree = 4 \<or> degree = 5) \<longleftrightarrow> degree = 4) \<and> ((degree = 3 \<or> degree = 4) \<and> \<not> (degree = 4 \<or> degree = 5) \<longleftrightarrow> degree = 3) \<and> ((degree = 4 \<or> degree = 5) \<and> \<not> (degree = 3 \<or> degree = 4) \<longleftrightarrow> degree = 5)"
  by arith

lemma the_opposite_questions_about_dissolution_receive_opposite_answers_under_the_same_limited_concession:
  fixes first established :: "'stage"
    and recent granted underOrdinaryRule dissolveForThisTie :: "'stage \<Rightarrow> bool"
  assumes initial: "recent first"
    and pastoral: "\<forall>s. recent s \<longrightarrow> granted s"
    and later: "underOrdinaryRule established"
    and limit: "\<forall>s. underOrdinaryRule s \<longrightarrow> \<not> granted s"
    and effect: "\<forall>s. granted s \<longrightarrow> \<not> dissolveForThisTie s"
  shows "(\<not> dissolveForThisTie first \<and> \<not> (\<not> dissolveForThisTie first \<longrightarrow> dissolveForThisTie first)) \<and> (granted first \<and> \<not> granted established) \<and> \<not> (\<forall>s. granted s)"
proof -
 note concession = gregorys_earlier_concession_to_recent_converts_does_not_determine_the_rule_after_the_same_community_is_established[where first=first and established=established and recent=recent and granted=granted and underOrdinaryRule=underOrdinaryRule, OF initial pastoral later limit]
 show ?thesis using concession effect by blast
qed

lemma ambroses_two_requirements_for_concord_in_marriage_separate_profession_from_initiation_and_recognition_of_the_same_giver:
  fixes christian catechumen other :: "'person"
    and professes baptized honorsGiver :: "'person \<Rightarrow> bool"
    and initiatedTogether seesCommonGift :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes profession: "professes christian \<and> professes catechumen"
    and missing: "\<not> baptized catechumen"
    and another: "\<not> honorsGiver other"
    and initiation: "\<forall>p q. initiatedTogether p q \<longrightarrow> baptized p \<and> baptized q"
    and gift: "\<forall>p q. seesCommonGift p q \<longrightarrow> honorsGiver p \<and> honorsGiver q"
  shows "(professes christian \<and> professes catechumen \<and> \<not> initiatedTogether christian catechumen) \<and> \<not> seesCommonGift christian other \<and> \<not> (\<forall>p q. professes p \<longrightarrow> professes q \<longrightarrow> initiatedTogether p q)"
  using assms by blast

lemma clermonts_exclusion_from_communion_does_not_by_itself_decide_whether_a_marital_bond_was_contracted:
  fixes pair :: "'union"
    and accused :: "'person"
    and party :: "'person \<Rightarrow> 'union \<Rightarrow> bool"
    and covered :: "'union \<Rightarrow> bool"
    and excluded :: "'person \<Rightarrow> bool"
  assumes membership: "party accused pair"
    and caseRule: "covered pair"
    and discipline: "\<forall>p u. party p u \<longrightarrow> covered u \<longrightarrow> excluded p"
  shows "excluded accused \<and> (\<exists>allows::'union \<Rightarrow> bool. \<exists>bars::'union \<Rightarrow> bool. allows pair \<and> \<not> bars pair \<and> (\<forall>u. \<not> covered u \<longrightarrow> (allows u \<longleftrightarrow> bars u)))"
proof -
 have expulsion: "excluded accused" using discipline membership caseRule by blast
 show ?thesis
  apply (intro conjI)
   apply (rule expulsion)
  apply (rule exI[of _ "\<lambda>u. True"])
  apply (rule exI[of _ "\<lambda>u. \<not> covered u"])
  using caseRule by simp
qed

lemma the_disciplinary_penalty_and_the_masters_rule_about_a_new_marriage_leave_the_preconversion_union_under_pauls_counsel:
  fixes prior proposed :: "'union"
    and accused :: "'person"
    and mixed alreadyBound willing mayForm remains :: "'union \<Rightarrow> bool"
    and party :: "'person \<Rightarrow> 'union \<Rightarrow> bool"
    and covered :: "'union \<Rightarrow> bool"
    and excluded :: "'person \<Rightarrow> bool"
  assumes oldMixed: "mixed prior"
    and bound: "alreadyBound prior"
    and peace: "willing prior"
    and pauline: "\<forall>u. mixed u \<longrightarrow> alreadyBound u \<longrightarrow> willing u \<longrightarrow> remains u"
    and newMixed: "mixed proposed"
    and proposal: "\<not> alreadyBound proposed"
    and formation: "\<forall>u. mixed u \<longrightarrow> \<not> alreadyBound u \<longrightarrow> \<not> mayForm u"
    and membership: "party accused proposed"
    and caseRule: "covered proposed"
    and discipline: "\<forall>p u. party p u \<longrightarrow> covered u \<longrightarrow> excluded p"
  shows "(excluded accused \<and> \<not> mayForm proposed) \<and> (remains prior \<and> prior \<noteq> proposed) \<and> \<not> (\<forall>u. mixed u \<longrightarrow> \<not> remains u)"
proof -
 note sanction = clermonts_exclusion_from_communion_does_not_by_itself_decide_whether_a_marital_bond_was_contracted[where pair=proposed and accused=accused and party=party and covered=covered and excluded=excluded, OF membership caseRule discipline]
 note contrast = the_shared_faith_rule_for_entering_a_marriage_cannot_settle_the_status_of_a_couple_already_married_before_conversion[where prior=prior and proposed=proposed and mixed=mixed and alreadyBound=alreadyBound and willing=willing and mayForm=mayForm and remains=remains, OF oldMixed bound peace pauline newMixed proposal formation]
 show ?thesis using sanction contrast by blast
qed

lemma proof_of_prohibited_kinship_can_require_separation_under_both_accounts_of_the_prior_bond:
  fixes pair :: "'union"
    and partyAdmission swornKin reputableInformedElders missingKin authorizedFinding withinRange separates :: "'union \<Rightarrow> bool"
  assumes alternatives: "partyAdmission pair \<or> swornKin pair \<or> (missingKin pair \<and> reputableInformedElders pair)"
    and admission: "\<forall>c. partyAdmission c \<longrightarrow> authorizedFinding c"
    and kinRule: "\<forall>c. swornKin c \<longrightarrow> authorizedFinding c"
    and substitution: "\<forall>c. missingKin c \<longrightarrow> reputableInformedElders c \<longrightarrow> authorizedFinding c"
    and prohibited: "withinRange pair"
    and separation: "\<forall>c. authorizedFinding c \<longrightarrow> withinRange c \<longrightarrow> separates c"
  shows "(authorizedFinding pair \<and> separates pair) \<and> (\<exists>first::'union \<Rightarrow> bool. \<exists>second::'union \<Rightarrow> bool. \<not> first pair \<and> second pair \<and> (\<forall>u. u \<noteq> pair \<longrightarrow> (first u \<longleftrightarrow> second u)))"
proof -
 note finding = urban_distinguishes_proof_by_recognized_witnesses_admission_and_inquiry_when_close_relatives_are_missing[where caseInView=pair and partyAdmission=partyAdmission and swornKin=swornKin and reputableInformedElders=reputableInformedElders and missingKin=missingKin and authorizedFinding=authorizedFinding, OF alternatives admission kinRule substitution]
 have shares: "authorizedFinding pair \<and> separates pair" using finding prohibited separation by blast
 have models: "\<exists>f g. \<not> f pair \<and> g pair \<and> (\<forall>u. u \<noteq> pair \<longrightarrow> (f u \<longleftrightarrow> g u))"
  apply (rule exI[of _ "\<lambda>u. False"])
  apply (rule exI[of _ "\<lambda>u. u = pair"])
  by simp
 show ?thesis using shares models by blast
qed

lemma the_generic_and_the_customary_uses_of_fornication_have_different_scope_in_the_fivefold_list:
  fixes listed other :: "'case"
    and illicitOutside conventionalSituation virginWrong broad narrow stuprum :: "'case \<Rightarrow> bool"
  assumes listedCase: "illicitOutside listed \<and> conventionalSituation listed"
    and contrast: "illicitOutside other \<and> \<not> conventionalSituation other \<and> virginWrong other"
    and broadRule: "\<forall>c. broad c \<longleftrightarrow> illicitOutside c"
    and narrowRule: "\<forall>c. narrow c \<longleftrightarrow> (illicitOutside c \<and> conventionalSituation c)"
    and specific: "\<forall>c. virginWrong c \<longrightarrow> stuprum c"
  shows "(broad listed \<and> narrow listed) \<and> (broad other \<and> stuprum other \<and> \<not> narrow other) \<and> \<not> (\<forall>c. broad c \<longrightarrow> narrow c)"
  using assms by metis

lemma violation_of_anothers_marriage_and_the_misuse_of_affinity_classify_by_different_relations_even_if_they_coincide_in_one_case:
  fixes joint unrelated :: "'case"
    and otherBond bloodTie affinity wrongful adultery incest :: "'case \<Rightarrow> bool"
  assumes first: "otherBond joint \<and> wrongful joint \<and> affinity joint \<and> \<not> bloodTie joint"
    and second: "otherBond unrelated \<and> \<not> bloodTie unrelated \<and> \<not> affinity unrelated"
    and marital: "\<forall>c. adultery c \<longleftrightarrow> otherBond c"
    and kin: "\<forall>c. incest c \<longleftrightarrow> (wrongful c \<and> (bloodTie c \<or> affinity c))"
  shows "(adultery joint \<and> incest joint \<and> \<not> bloodTie joint) \<and> (adultery unrelated \<and> \<not> incest unrelated) \<and> \<not> (\<forall>c. adultery c \<longrightarrow> incest c)"
  using assms by metis

lemma the_historical_provision_after_abduction_can_free_the_woman_while_remitting_one_penalty_without_acquitting_the_captor:
  fixes caseGiven :: "'case"
    and violenceEstablished sanctuaryCase freeFromCaptor capitalPenalty otherLiability :: "'case \<Rightarrow> bool"
  assumes finding: "violenceEstablished caseGiven"
    and protection: "sanctuaryCase caseGiven"
    and releaseRule: "\<forall>c. sanctuaryCase c \<longrightarrow> violenceEstablished c \<longrightarrow> freeFromCaptor c"
    and remission: "\<forall>c. sanctuaryCase c \<longrightarrow> \<not> capitalPenalty c"
    and consequence: "\<forall>c. sanctuaryCase c \<longrightarrow> violenceEstablished c \<longrightarrow> otherLiability c"
  shows "(freeFromCaptor caseGiven \<and> \<not> capitalPenalty caseGiven \<and> otherLiability caseGiven) \<and> \<not> (\<forall>c. \<not> capitalPenalty c \<longrightarrow> \<not> otherLiability c)"
  using assms by blast

lemma the_nephews_wife_and_the_sponsored_child_exhibit_different_grounds_of_a_marriage_impediment_beyond_shared_blood:
  fixes speaker nephew wife sponsor child :: "'person"
    and blood spouse affine receives spiritual mayMarry :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes relative: "blood speaker nephew"
    and union: "spouse nephew wife"
    and outside: "\<not> blood speaker wife"
    and link: "\<forall>x y z. blood x y \<longrightarrow> spouse y z \<longrightarrow> affine x z"
    and reciprocal: "\<forall>x y. affine x y \<longrightarrow> affine y x"
    and baptism: "receives sponsor child"
    and rite: "\<forall>x y. receives x y \<longrightarrow> spiritual x y"
    and familyBar: "\<forall>x y. affine x y \<longrightarrow> \<not> mayMarry x y"
    and spiritualBar: "\<forall>x y. spiritual x y \<longrightarrow> \<not> mayMarry x y"
  shows "(affine speaker wife \<and> affine wife speaker \<and> \<not> blood speaker wife \<and> \<not> mayMarry speaker wife) \<and> (spiritual sponsor child \<and> \<not> mayMarry sponsor child) \<and> \<not> (\<forall>x y. \<not> mayMarry x y \<longrightarrow> blood x y)"
  using assms by metis

lemma the_prohibition_concerning_the_confessor_and_his_penitent_addresses_the_minister_who_received_her:
  fixes priest sponsor penitent child son :: "'person"
    and receivesPenance sponsors parent directBar directCase :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes confession: "receivesPenance priest penitent"
    and washing: "sponsors sponsor child"
    and penitential: "\<forall>x y. receivesPenance x y \<longrightarrow> parent x y"
    and baptismal: "\<forall>x y. sponsors x y \<longrightarrow> parent x y"
    and rule: "\<forall>x y. parent x y \<longrightarrow> directBar x y"
    and different: "son \<noteq> priest"
    and identifies: "\<forall>x y. directCase x y \<longleftrightarrow> x = priest \<and> y = penitent"
  shows "(parent priest penitent \<and> directBar priest penitent \<and> directCase priest penitent) \<and> (parent sponsor child \<and> directBar sponsor child) \<and> \<not> directCase son penitent \<and> \<not> (\<forall>x. directCase x penitent)"
proof -
 note bounds = different_rites_can_ground_spiritual_parenthood_without_requiring_descent_by_blood[where priest=priest and sponsor=sponsor and penitent=penitent and child=child and receivesPenance=receivesPenance and sponsors=sponsors and parent=parent and spirituallyBarred=directBar, OF confession washing penitential baptismal rule]
 have here: "directCase priest penitent" using identifies by blast
 have elsewhere: "\<not> directCase son penitent" using identifies different by blast
 show ?thesis using bounds here elsewhere by blast
qed

lemma the_stepmothers_later_sponsorship_does_not_confer_on_her_the_unilateral_power_to_leave_the_existing_union:
  fixes household :: "'case"
    and later prior separateForTie bothAgree temporary mayAbstain :: "'case \<Rightarrow> bool"
  assumes sponsorship: "later household"
    and sequence: "\<forall>x. later x \<longrightarrow> \<not> prior x"
    and ground: "\<forall>x. separateForTie x \<longrightarrow> prior x"
    and dissent: "\<not> bothAgree household"
    and apostolic: "\<forall>x. mayAbstain x \<longrightarrow> bothAgree x \<and> temporary x"
  shows "\<not> separateForTie household \<and> \<not> mayAbstain household \<and> \<not> (\<forall>x. later x \<longrightarrow> separateForTie x) \<and> (\<forall>x. mayAbstain x \<longrightarrow> temporary x)"
proof -
 note intact = a_sponsorship_acquired_after_marriage_cannot_supply_a_prior_spiritual_impediment[where existing=household and aroseLater=later and presentBefore=prior and separableForPriorTie=separateForTie, OF sponsorship sequence ground]
 have permission: "\<not> mayAbstain household" using dissent apostolic by blast
 show ?thesis using intact permission sponsorship apostolic by blast
qed

end
