theory Aquinas_TheTruthOfAnUtteranceAndItsDirectionToGod
  imports Aquinas_JusticeSharedEndsAndTheOrderingOfFallenSpirits
begin

lemma a_more_acute_speaker_can_disclose_a_truth_without_satisfying_the_condition_for_illumination:
  fixes teaching report :: "'act"
    and higher lower :: "'agent"
    and speaker :: "'act \<Rightarrow> 'agent"
    and manifests firstTruth enlightens :: "'act \<Rightarrow> bool"
    and acuteness :: "'agent \<Rightarrow> nat"
  assumes "manifests teaching \<and> manifests report"
    "firstTruth teaching \<and> \<not> firstTruth report"
    "\<forall> x. enlightens x \<longrightarrow> firstTruth x"
    "acuteness lower < acuteness higher"
    "speaker report = higher"
  shows "(manifests report \<and> \<not> enlightens report) \<and> acuteness lower < acuteness (speaker report) \<and> \<not> (\<forall> x. manifests x \<longrightarrow> enlightens x)"
  using a_feature_shared_by_illumination_and_speech_does_not_suffice_to_identify_their_extensions[where teaching=teaching and asking=report and manifests=manifests and firstTruth=firstTruth and enlightens=enlightens, OF assms(1-3)] assms(4,5) by metis

lemma an_inequality_of_light_alone_does_not_supply_a_missing_natural_object_to_the_recipient:
  fixes moon lower higher :: "'receiver"
    and brightness :: "'receiver \<Rightarrow> nat"
    and natural knows :: "'receiver \<Rightarrow> 'object \<Rightarrow> bool"
    and lacksLight :: "'receiver \<Rightarrow> bool"
  assumes "lacksLight moon"
    "brightness lower < brightness higher"
    "\<forall> x. natural lower x \<longrightarrow> knows lower x"
  shows "(lacksLight moon \<and> brightness lower < brightness higher) \<and> \<not> (\<exists> x. natural lower x \<and> \<not> knows lower x)"
  using assms by blast

lemma where_illumination_includes_purification_an_impure_source_cannot_confer_it_even_if_it_conveys_a_truth:
  fixes fallen :: "'agent"
    and impure purifies perfects enlightens reportsTrue :: "'agent \<Rightarrow> bool"
  assumes "impure fallen"
    "\<forall> x. impure x \<longrightarrow> \<not> purifies x"
    "\<forall> x. enlightens x \<longrightarrow> purifies x \<and> perfects x"
    "reportsTrue fallen"
  shows "(reportsTrue fallen \<and> \<not> enlightens fallen) \<and> \<not> (\<forall> x. reportsTrue x \<longrightarrow> enlightens x)"
  using assms by blast

lemma sirachs_warning_about_dreams_requires_a_divine_visitation_for_trust_and_does_not_identify_appearance_with_authority:
  fixes dream visitation :: "'vision"
    and appears fromGod trust :: "'vision \<Rightarrow> bool"
  assumes "appears dream \<and> appears visitation"
    "\<not> fromGod dream \<and> fromGod visitation"
    "\<forall> x. trust x \<longrightarrow> fromGod x"
  shows "(appears dream \<and> \<not> trust dream) \<and> dream \<noteq> visitation \<and> \<not> (\<forall> x. appears x \<longrightarrow> trust x)"
  using assms by metis

lemma disclosing_a_private_conception_to_a_peer_can_be_speech_even_when_the_speakers_end_excludes_proper_illumination:
  fixes report :: "'act"
    and manifests speaks directed lights trueReport :: "'act \<Rightarrow> bool"
  assumes "manifests report"
    "\<forall> x. manifests x \<longrightarrow> speaks x"
    "\<not> directed report"
    "\<forall> x. lights x \<longrightarrow> directed x"
    "trueReport report"
  shows "(speaks report \<and> trueReport report \<and> \<not> lights report) \<and> \<not> (\<forall> x. speaks x \<longrightarrow> trueReport x \<longrightarrow> lights x)"
  using demons_can_communicate_without_illuminating_one_another[where fallen=report and manifestsConcept=manifests and speaks=speaks and intendsDivineOrder=directed and illuminates=lights, OF assms(1-4)] assms(5) by blast

lemma a_single_true_content_can_be_disclosed_in_two_acts_with_different_ends_and_different_claims_to_illumination:
  fixes teaching telling :: "'act"
    and expressed :: "'act \<Rightarrow> 'content"
    and trueContent :: "'content \<Rightarrow> bool"
    and manifests ordered illuminates :: "'act \<Rightarrow> bool"
  assumes "expressed teaching = expressed telling"
    "trueContent (expressed teaching)"
    "manifests teaching \<and> manifests telling"
    "ordered teaching \<and> \<not> ordered telling"
    "\<forall> x. illuminates x \<longleftrightarrow> manifests x \<and> ordered x"
  shows "(trueContent (expressed telling) \<and> illuminates teaching \<and> \<not> illuminates telling) \<and> \<not> (\<forall> x y. expressed x = expressed y \<longrightarrow> illuminates x \<longrightarrow> illuminates y)"
  using assms by metis

lemma connatural_possession_blocks_initial_instruction_in_natural_objects_even_where_a_mystery_is_learned_later:
  fixes early later :: "'stage"
    and existsAt naturalForm mystery :: "'stage \<Rightarrow> bool"
  assumes "\<forall> t. existsAt t \<longrightarrow> naturalForm t"
    "existsAt early \<and> \<not> mystery early"
    "existsAt later \<and> mystery later"
  shows "(naturalForm early \<and> naturalForm later) \<and> early \<noteq> later \<and> \<not> (\<exists> s t. existsAt s \<and> existsAt t \<and> \<not> naturalForm s \<and> naturalForm t)"
  using a_connaturally_possessed_form_precludes_an_initial_lack_while_later_disclosure_can_supply_a_previously_unknown_mystery[where early=early and later=later and existsAt=existsAt and naturalForm=naturalForm and knowsMystery=mystery, OF assms] by metis

end
