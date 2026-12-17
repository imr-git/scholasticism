theory Aquinas_SupplementReparationAndCost
  imports Aquinas_SupplementWorksAndRewards
begin

lemma divine_displeasure_in_suffering_as_such_would_exclude_reparation_only_if_its_cost_had_to_be_the_pleasing_feature:
  fixes suffering :: "'e"
    and pleasingAsPain reparative :: "'e \<Rightarrow> bool"
  assumes "\<not> pleasingAsPain suffering"
      "(\<forall> x. reparative x \<longrightarrow> pleasingAsPain x)"
  shows "\<not> reparative suffering"
  using assms by blast

lemma opposite_orders_of_charity_and_felt_pain_create_a_paradox_only_if_efficacy_follows_felt_pain:
  fixes moreCharitable lessCharitable :: "'e"
    and feltPain efficacy :: "'e \<Rightarrow> nat"
  assumes "feltPain moreCharitable < feltPain lessCharitable"
      "(\<forall> x y. feltPain x < feltPain y \<longrightarrow> efficacy x < efficacy y)"
  shows "efficacy moreCharitable < efficacy lessCharitable"
  using assms by blast

lemma an_unpenal_honor_is_a_counterexample_to_every_honor_being_penal:
  fixes gift :: "'e"
    and honorsGod costly :: "'e \<Rightarrow> bool"
  assumes "honorsGod gift"
      "\<not> costly gift"
  shows "\<not> ((\<forall> x. honorsGod x \<longrightarrow> costly x))"
  using assms by blast

lemma gregorys_proportion_requires_greater_penitential_lament_for_the_greater_injury:
  fixes first second :: "'e"
    and damage lament :: "'e \<Rightarrow> nat"
  assumes "damage first < damage second"
      "(\<forall> x y. damage x < damage y \<longrightarrow> lament x < lament y)"
  shows "lament first < lament second"
  using assms by blast

lemma the_medicinal_argument_connects_full_penitential_cure_to_a_penal_work:
  fixes act :: "'e"
    and satisfactory treatsWound penal :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. satisfactory x \<longrightarrow> treatsWound x)"
      "(\<forall> x. treatsWound x \<longrightarrow> penal x)"
  shows "satisfactory act \<longrightarrow> penal act"
  using assms by blast

lemma a_penalty_can_be_acceptable_under_justice_without_being_pleasing_as_pain:
  fixes penalty :: "'e"
    and pain justice :: "'f"
    and pleasingUnder :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> pleasingUnder penalty pain"
      "pleasingUnder penalty justice"
  shows "pain \<noteq> justice"
  using assms by metis

lemma greater_readiness_can_lower_felt_difficulty_while_increasing_efficacy:
  fixes eager reluctant :: "'e"
    and experiencedDifficulty efficacy :: "'e \<Rightarrow> nat"
  assumes "experiencedDifficulty eager < experiencedDifficulty reluctant"
      "efficacy reluctant < efficacy eager"
  shows "\<not> ((\<forall> x y. experiencedDifficulty x < experiencedDifficulty y \<longrightarrow> efficacy x \<le> efficacy y))"
  using assms by fastforce

lemma a_work_honoring_god_without_cost_does_not_pay_the_particular_debt_arising_from_an_offense:
  fixes work :: "'e"
    and honorsGod costsAgent paysOffenseDebt :: "'e \<Rightarrow> bool"
  assumes "honorsGod work"
      "\<not> costsAgent work"
      "(\<forall> x. paysOffenseDebt x \<longrightarrow> costsAgent x)"
  shows "honorsGod work \<and> \<not> paysOffenseDebt work"
  using assms by blast

lemma excluding_every_element_of_agency_from_affliction_would_preclude_merit_and_reparation:
  fixes affliction :: "'e"
    and freelyUsed meritorious satisfactory :: "'e \<Rightarrow> bool"
  assumes "\<not> freelyUsed affliction"
      "(\<forall> x. meritorious x \<longrightarrow> freelyUsed x)"
      "(\<forall> x. satisfactory x \<longrightarrow> meritorious x)"
  shows "\<not> satisfactory affliction"
  using assms by blast

lemma a_shared_trial_would_imply_a_shared_effect_only_if_its_effect_were_independent_of_the_sufferer:
  fixes justPerson unjustPerson :: "'e"
    and trial :: "'f"
    and suffers gainsReparation :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "suffers justPerson trial"
      "suffers unjustPerson trial"
      "gainsReparation justPerson trial"
      "(\<forall> x y t. suffers x t \<longrightarrow> suffers y t \<longrightarrow> gainsReparation x t \<longrightarrow> gainsReparation y t)"
  shows "gainsReparation unjustPerson trial"
  using assms by blast

lemma jobs_case_counters_a_universal_inference_from_affliction_to_a_personal_past_offense:
  fixes job :: "'e"
    and afflicted guiltyOfPersonalOffense :: "'e \<Rightarrow> bool"
  assumes "afflicted job"
      "\<not> guiltyOfPersonalOffense job"
  shows "\<not> ((\<forall> x. afflicted x \<longrightarrow> guiltyOfPersonalOffense x))"
  using assms by blast

lemma tribulation_leads_to_purification_through_patience_on_the_glosss_reading:
  fixes caseOfTrial :: "'e"
    and tribulation patientEndurance tested purity :: "'e \<Rightarrow> bool"
  assumes "tribulation caseOfTrial"
      "(\<forall> x. tribulation x \<longrightarrow> patientEndurance x)"
      "(\<forall> x. patientEndurance x \<longrightarrow> tested x)"
      "(\<forall> x. tested x \<longrightarrow> purity x)"
  shows "purity caseOfTrial"
  using assms by blast

lemma patiently_borne_punishment_for_an_unrecognized_fault_counters_a_requirement_of_explicit_recollection:
  fixes trial :: "'e"
    and satisfactory consciousOfFault :: "'e \<Rightarrow> bool"
  assumes "satisfactory trial"
      "\<not> consciousOfFault trial"
  shows "\<not> ((\<forall> x. satisfactory x \<longrightarrow> consciousOfFault x))"
  using assms by blast

lemma patient_use_can_be_voluntary_when_the_occurrence_of_the_trial_is_involuntary:
  fixes trial :: "'e"
    and controlsOccurrence canBearPatiently canMakeVoluntaryUse :: "'e \<Rightarrow> bool"
  assumes "\<not> controlsOccurrence trial"
      "canBearPatiently trial"
      "(\<forall> x. canBearPatiently x \<longrightarrow> canMakeVoluntaryUse x)"
  shows "\<not> controlsOccurrence trial \<and> canMakeVoluntaryUse trial"
  using assms by blast

lemma the_same_trial_can_have_different_effects_in_two_recipients:
  fixes patient impatient :: "'e"
    and trial :: "'f"
    and undergoes purifiedBy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "undergoes patient trial"
      "undergoes impatient trial"
      "purifiedBy patient trial"
      "\<not> purifiedBy impatient trial"
  shows "\<not> ((\<forall> x y t. undergoes x t \<longrightarrow> undergoes y t \<longrightarrow> purifiedBy x t \<longrightarrow> purifiedBy y t))"
  using assms by blast

lemma a_trial_attributed_to_the_common_condition_can_be_an_occasion_for_virtue_without_implying_a_personal_fault:
  fixes trial :: "'e"
    and fromCommonCondition personalFault meritOpportunity guardsAgainstSin :: "'e \<Rightarrow> bool"
  assumes "fromCommonCondition trial"
      "\<not> personalFault trial"
      "meritOpportunity trial \<and> guardsAgainstSin trial"
  shows "(\<exists> x. fromCommonCondition x \<and> \<not> personalFault x \<and> meritOpportunity x \<and> guardsAgainstSin x)"
  using assms by blast

lemma a_prayer_that_relaxes_sadness_would_lack_penal_character_only_if_sadness_were_the_only_kind_of_cost:
  fixes prayer :: "'e"
    and easesSadness costly satisfactory :: "'e \<Rightarrow> bool"
  assumes "easesSadness prayer"
      "(\<forall> x. easesSadness x \<longrightarrow> \<not> costly x)"
      "(\<forall> x. satisfactory x \<longrightarrow> costly x)"
  shows "\<not> satisfactory prayer"
  using assms by blast

lemma a_division_into_bodily_and_spiritual_disorders_covers_the_cases_without_proving_that_a_third_remedy_is_redundant:
  fixes bodily spiritual addressedByFasting addressedByPrayer :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. bodily x \<or> spiritual x)"
      "(\<forall> x. bodily x \<longrightarrow> addressedByFasting x)"
      "(\<forall> x. spiritual x \<longrightarrow> addressedByPrayer x)"
  shows "(\<forall> x. addressedByFasting x \<or> addressedByPrayer x)"
  using assms by blast

lemma universal_scope_of_almsgiving_does_not_itself_imply_that_every_recipient_can_perform_it:
  fixes fault :: "'e"
    and poor :: "'f"
    and almsCanAddress :: "'e \<Rightarrow> bool"
    and canGive :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. almsCanAddress x)"
      "\<not> canGive poor"
  shows "almsCanAddress fault \<and> \<not> canGive poor"
  using assms by blast

lemma different_species_of_fault_need_different_remedies_only_if_the_remedy_assignment_is_injective:
  fixes first second :: "'e"
    and remedy :: "'e \<Rightarrow> 'f"
  assumes "first \<noteq> second"
      "(\<forall> x y. remedy x = remedy y \<longrightarrow> x = y)"
  shows "remedy first \<noteq> remedy second"
  using assms by blast

lemma a_prescribed_work_outside_all_three_heads_would_disprove_the_threefold_classification:
  fixes pilgrimage :: "'e"
    and prescribed fallsUnderAlms fallsUnderFasting fallsUnderPrayer :: "'e \<Rightarrow> bool"
  assumes "prescribed pilgrimage"
      "\<not> (fallsUnderAlms pilgrimage \<or> fallsUnderFasting pilgrimage \<or> fallsUnderPrayer pilgrimage)"
  shows "\<not> ((\<forall> x. prescribed x \<longrightarrow> fallsUnderAlms x \<or> fallsUnderFasting x \<or> fallsUnderPrayer x))"
  using assms by blast

lemma a_spiritually_delightful_prayer_can_still_cost_the_body:
  fixes prayer :: "'e"
    and spirituallyDelightful bodilyLabor :: "'e \<Rightarrow> bool"
  assumes "spirituallyDelightful prayer"
      "bodilyLabor prayer"
  shows "\<not> ((\<forall> x. spirituallyDelightful x \<longrightarrow> \<not> bodilyLabor x))"
  using assms by blast

lemma a_fault_can_concern_bodily_possessions_without_having_bodily_pleasure_as_its_completion:
  fixes avarice :: "'e"
    and seeksExternalGoods completedInBodilyPleasure :: "'e \<Rightarrow> bool"
  assumes "seeksExternalGoods avarice"
      "\<not> completedInBodilyPleasure avarice"
  shows "\<not> ((\<forall> x. seeksExternalGoods x \<longrightarrow> completedInBodilyPleasure x))"
  using assms by blast

lemma a_substitute_can_be_assigned_when_the_fitting_remedy_is_inaccessible:
  fixes person :: "'e"
    and fasting alms :: "'f"
    and canPerform :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and addressesFault :: "'f \<Rightarrow> bool"
  assumes "\<not> canPerform person fasting"
      "canPerform person alms"
      "addressesFault alms"
  shows "(\<exists> w. w \<noteq> fasting \<and> canPerform person w \<and> addressesFault w)"
  using assms by metis

lemma classifying_each_fault_by_one_of_three_roots_allows_many_species_per_root:
  fixes root :: "'e \<Rightarrow> 'f"
    and flesh eyes pride :: "'f"
    and rootTreatment :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. root x = flesh \<or> root x = eyes \<or> root x = pride)"
      "rootTreatment flesh \<and> rootTreatment eyes \<and> rootTreatment pride"
  shows "(\<forall> x. rootTreatment (root x))"
  using assms by metis

lemma one_work_can_fall_under_several_heads_of_satisfaction:
  fixes work :: "'e"
    and benefitsNeighbor bodilyAffliction almsInKind fastingInKind :: "'e \<Rightarrow> bool"
  assumes "benefitsNeighbor work"
      "bodilyAffliction work"
      "(\<forall> x. benefitsNeighbor x \<longrightarrow> almsInKind x)"
      "(\<forall> x. bodilyAffliction x \<longrightarrow> fastingInKind x)"
  shows "almsInKind work \<and> fastingInKind work"
  using assms by blast

datatype reparative_work = AlmsWork | FastWork | PrayerWork
datatype penitential_good = ExternalGood | BodilyGood | SpiritualGood
datatype root_of_offense = DesireOfEyes | DesireOfFlesh | PrideOfLife
datatype object_of_offense = AgainstNeighbor | AgainstSelf | AgainstGod

fun remedy_for_good where
  "remedy_for_good ExternalGood = AlmsWork" |
  "remedy_for_good BodilyGood = FastWork" |
  "remedy_for_good SpiritualGood = PrayerWork"

fun remedy_for_root where
  "remedy_for_root DesireOfEyes = AlmsWork" |
  "remedy_for_root DesireOfFlesh = FastWork" |
  "remedy_for_root PrideOfLife = PrayerWork"

fun remedy_for_object where
  "remedy_for_object AgainstNeighbor = AlmsWork" |
  "remedy_for_object AgainstSelf = FastWork" |
  "remedy_for_object AgainstGod = PrayerWork"

lemma the_three_classifications_match_exactly_on_the_corresponding_triples:
  "(remedy_for_good good = remedy_for_root root \<and> remedy_for_root root = remedy_for_object target) \<longleftrightarrow>
    ((good = ExternalGood \<and> root = DesireOfEyes \<and> target = AgainstNeighbor) \<or>
     (good = BodilyGood \<and> root = DesireOfFlesh \<and> target = AgainstSelf) \<or>
     (good = SpiritualGood \<and> root = PrideOfLife \<and> target = AgainstGod))"
  by (cases good; cases root; cases target; simp)

end
