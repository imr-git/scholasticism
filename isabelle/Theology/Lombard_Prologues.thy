theory Lombard_Prologues
  imports Lombard_Things_And_Signs
begin

lemma the_samaritan_figure_supplies_a_ground_for_hope:
  assumes "extra keeper care" "\<And>w. extra keeper w \<Longrightarrow> promised keeper w"
    "promised keeper care \<Longrightarrow> promised author labour" "\<And>p w. promised p w \<Longrightarrow> expects p w"
  shows "expects keeper care \<and> expects author labour" using assms by blast

lemma disagreement_by_preference_does_not_overturn_a_true_claim:
  "\<exists>(true_of :: unit \<Rightarrow> bool) (assents :: bool \<Rightarrow> unit \<Rightarrow> bool).
    true_of () \<and> assents True () \<and> \<not> assents False () \<and> \<not> (\<forall>r p. true_of p \<longrightarrow> assents r p)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>r _. r"]) (auto simp: all_bool_eq ex_bool_eq)

lemma the_compilation_serves_a_reader_who_needs_the_collected_witnesses:
  assumes "needs reader saying" "included saying" "\<And>r s. needs r s \<Longrightarrow> included s \<Longrightarrow> finds r s"
    "\<And>s. included s \<Longrightarrow> cited (witness s)"
  shows "(\<exists>r s. needs r s \<and> finds r s \<and> cited (witness s)) \<and> \<not> (\<forall>r s. \<not> (needs r s \<and> finds r s))"
  using assms by blast

lemma a_prefixed_title_can_locate_a_sought_passage:
  assumes "entry q = chapter p" "\<And>x. contains (chapter x) x"
  shows "contains (entry q) p" using assms by simp

lemma explaining_sacramental_remedy_presupposes_the_prior_account_of_injury:
  fixes stage :: "'t \<Rightarrow> nat"
  assumes "stage fall < stage restoration" "stage restoration < stage remedies"
  shows "stage fall < stage remedies \<and> \<not> stage remedies \<le> stage fall" using assms by auto

lemma the_mission_orders_redemption_toward_adoption:
  assumes "for_end sending redemption" "for_end redemption adoption"
    "\<And>a b c. for_end a b \<Longrightarrow> for_end b c \<Longrightarrow> for_end a c"
  shows "for_end sending redemption \<and> for_end sending adoption" using assms by blast

lemma grace_and_truth_name_distinct_fulfilments_at_the_advent:
  assumes "appearance arrival" "\<And>e. appearance e \<Longrightarrow> e = sending"
    "fulfils_law arrival" "fulfils_promise arrival" "\<And>e. fulfils_law e \<Longrightarrow> grace e"
    "\<And>e. fulfils_promise e \<Longrightarrow> truth e"
  shows "arrival = sending \<and> grace arrival \<and> truth arrival" using assms by blast

lemma the_return_to_signs_preserves_the_earlier_account_of_things:
  assumes inclusion: "\<And>x. sign x \<Longrightarrow> thing x" and remainder: "\<exists>x. thing x \<and> \<not> sign x"
    and rite: "sign rite" and reference: "\<And>x. sign x \<Longrightarrow> \<exists>y. points x y"
  shows "thing rite \<and> (\<exists>y. points rite y) \<and> \<not> (\<forall>x. thing x \<longrightarrow> sign x)"
proof -
  have "(\<forall>x. sign x \<longrightarrow> thing x) \<and> \<not> (\<forall>x. thing x \<longrightarrow> sign x)"
    by (rule things_extend_beyond_signs[where sign=sign and thing=thing]) (use inclusion remainder in auto)
  with rite reference show ?thesis by blast
qed

lemma making_an_existing_testimony_accessible_can_disclose_a_ground_of_faith_already_in_place:
  fixes teaching :: "'claim"
    and source :: "'witness"
    and student :: "'reader"
    and supports :: "'witness \<Rightarrow> 'claim \<Rightarrow> bool"
    and presented :: "'witness \<Rightarrow> bool"
    and accessible :: "'reader \<Rightarrow> 'witness \<Rightarrow> bool"
    and alreadyAttested :: "'claim \<Rightarrow> bool"
  assumes document: "supports source teaching"
    and prior: "\<forall>s p. supports s p \<longrightarrow> alreadyAttested p"
    and selection: "presented source"
    and instruction: "\<forall>s. presented s \<longrightarrow> accessible student s"
  shows "alreadyAttested teaching \<and> (\<exists>s. supports s teaching \<and> accessible student s) \<and> \<not> (\<forall>s. accessible student s \<longrightarrow> \<not> supports s teaching)"
  using assms by blast

lemma selecting_teachers_only_for_agreement_with_a_preference_cannot_by_itself_establish_their_claim:
  fixes favored rejected :: "'claim"
    and speaker :: "'teacher"
    and wanted trueOf :: "'claim \<Rightarrow> bool"
    and teaches :: "'teacher \<Rightarrow> 'claim \<Rightarrow> bool"
    and chosen :: "'teacher \<Rightarrow> bool"
  assumes desire: "wanted favored \<and> \<not> wanted rejected"
    and truths: "\<not> trueOf favored \<and> trueOf rejected"
    and teaching: "teaches speaker favored"
    and selection: "\<forall>t p. teaches t p \<longrightarrow> wanted p \<longrightarrow> chosen t"
  shows "(chosen speaker \<and> teaches speaker favored \<and> \<not> trueOf favored) \<and> (trueOf rejected \<and> \<not> wanted rejected) \<and> \<not> (\<forall>t p. chosen t \<longrightarrow> teaches t p \<longrightarrow> trueOf p)"
  using assms by blast

lemma hilarys_confession_of_one_god_and_of_the_sons_deity_excludes_both_separation_of_nature_and_identity_of_persons:
  fixes father son :: "'person"
    and divineNature :: "'nature"
    and hasNature :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and isDivine :: "'person \<Rightarrow> bool"
  assumes fatherDivine: "isDivine father"
    and sonDivine: "isDivine son"
    and oneDivinity: "\<forall>p n. isDivine p \<longrightarrow> (hasNature p n \<longleftrightarrow> n = divineNature)"
    and distinction: "father \<noteq> son"
  shows "(hasNature father divineNature \<and> hasNature son divineNature \<and> father \<noteq> son) \<and> \<not> (\<exists>m n. hasNature father m \<and> hasNature son n \<and> m \<noteq> n) \<and> \<not> (\<forall>p q. hasNature p divineNature \<longrightarrow> hasNature q divineNature \<longrightarrow> p = q)"
proof -
 have father: "hasNature father divineNature" using oneDivinity fatherDivine by blast
 have son: "hasNature son divineNature" using oneDivinity sonDivine by blast
 have shared: "\<And>m n. hasNature father m \<Longrightarrow> hasNature son n \<Longrightarrow> m = n"
  using oneDivinity fatherDivine sonDivine by metis
 show ?thesis using father son shared distinction by blast
qed

lemma augustines_free_corrector_can_reject_an_authors_error_by_scriptural_or_rational_evidence_without_rejecting_canonical_testimony:
  fixes canonicalTeaching humanError unsupportedCharge :: "'claim"
    and canonical humanWriting establishedFalse shownByScripture shownByReason merePreference shouldRetain correctable :: "'claim \<Rightarrow> bool"
  assumes scriptural: "canonical canonicalTeaching"
    and firm: "\<forall>p. canonical p \<longrightarrow> shouldRetain p"
    and author: "humanWriting humanError"
    and refuted: "establishedFalse humanError"
    and evidence: "shownByScripture humanError \<or> shownByReason humanError"
    and correction: "\<forall>p. humanWriting p \<longrightarrow> establishedFalse p \<longrightarrow> (shownByScripture p \<or> shownByReason p) \<longrightarrow> correctable p"
    and opinion: "merePreference unsupportedCharge \<and> \<not> shownByScripture unsupportedCharge \<and> \<not> shownByReason unsupportedCharge"
    and grounds: "\<forall>p. correctable p \<longrightarrow> shownByScripture p \<or> shownByReason p"
  shows "(shouldRetain canonicalTeaching \<and> correctable humanError) \<and> (merePreference unsupportedCharge \<and> \<not> correctable unsupportedCharge) \<and> \<not> (\<forall>p. merePreference p \<longrightarrow> correctable p)"
  using assms by blast

lemma a_collection_can_be_useful_to_the_reader_and_its_author_while_its_claims_remain_open_to_reasoned_correction:
  fixes reader :: "'reader"
    and needs finds :: "'reader \<Rightarrow> 'saying \<Rightarrow> bool"
    and saying :: "'saying"
    and included :: "'saying \<Rightarrow> bool"
    and witness :: "'saying \<Rightarrow> 'witness"
    and cited :: "'witness \<Rightarrow> bool"
    and canonicalTeaching humanError unsupportedCharge :: "'claim"
    and canonical humanWriting establishedFalse shownByScripture shownByReason merePreference shouldRetain correctable :: "'claim \<Rightarrow> bool"
  assumes need: "needs reader saying"
    and selection: "included saying"
    and access: "\<forall>r s. needs r s \<longrightarrow> included s \<longrightarrow> finds r s"
    and documentation: "\<forall>s. included s \<longrightarrow> cited (witness s)"
    and scriptural: "canonical canonicalTeaching"
    and firm: "\<forall>p. canonical p \<longrightarrow> shouldRetain p"
    and author: "humanWriting humanError"
    and refuted: "establishedFalse humanError"
    and evidence: "shownByScripture humanError \<or> shownByReason humanError"
    and correction: "\<forall>p. humanWriting p \<longrightarrow> establishedFalse p \<longrightarrow> (shownByScripture p \<or> shownByReason p) \<longrightarrow> correctable p"
    and opinion: "merePreference unsupportedCharge \<and> \<not> shownByScripture unsupportedCharge \<and> \<not> shownByReason unsupportedCharge"
    and grounds: "\<forall>p. correctable p \<longrightarrow> shownByScripture p \<or> shownByReason p"
  shows "(\<exists>r s. needs r s \<and> finds r s \<and> cited (witness s)) \<and> (shouldRetain canonicalTeaching \<and> correctable humanError) \<and> \<not> (\<forall>p. merePreference p \<longrightarrow> correctable p)"
proof -
 have accessRule: "\<And>r s. needs r s \<Longrightarrow> included s \<Longrightarrow> finds r s" using access by blast
 have citationRule: "\<And>s. included s \<Longrightarrow> cited (witness s)" using documentation by blast
 note useful = the_compilation_serves_a_reader_who_needs_the_collected_witnesses[where reader=reader and needs=needs and finds=finds and saying=saying and included=included and witness=witness and cited=cited, OF need selection accessRule citationRule]
 note test = augustines_free_corrector_can_reject_an_authors_error_by_scriptural_or_rational_evidence_without_rejecting_canonical_testimony[where canonicalTeaching=canonicalTeaching and humanError=humanError and unsupportedCharge=unsupportedCharge and canonical=canonical and humanWriting=humanWriting and establishedFalse=establishedFalse and shownByScripture=shownByScripture and shownByReason=shownByReason and merePreference=merePreference and shouldRetain=shouldRetain and correctable=correctable, OF scriptural firm author refuted evidence correction opinion grounds]
 show ?thesis using useful test by blast
qed

lemma being_called_god_of_this_age_on_account_of_the_worldly_who_follow_a_tempter_does_not_give_the_tempter_the_work_of_the_creator:
  fixes creator tempter :: "'agent"
    and adherent :: "'person"
    and worldly :: "'person \<Rightarrow> bool"
    and follows :: "'person \<Rightarrow> 'agent \<Rightarrow> bool"
    and calledGodOfAge madeTheWorld trueGod :: "'agent \<Rightarrow> bool"
  assumes persons: "tempter \<noteq> creator"
    and worldling: "worldly adherent"
    and following: "follows adherent tempter"
    and appellation: "\<forall>a p. worldly p \<longrightarrow> follows p a \<longrightarrow> calledGodOfAge a"
    and creation: "madeTheWorld creator"
    and oneCreator: "\<forall>a. madeTheWorld a \<longrightarrow> a = creator"
    and deity: "\<forall>a. trueGod a \<longrightarrow> madeTheWorld a"
  shows "(calledGodOfAge tempter \<and> \<not> madeTheWorld tempter \<and> \<not> trueGod tempter) \<and> madeTheWorld creator \<and> \<not> (\<forall>a. calledGodOfAge a \<longrightarrow> madeTheWorld a)"
using assms by metis

lemma an_influence_on_the_readers_preference_is_compatible_with_the_readers_choosing_a_teacher_for_a_false_claim:
  fixes tempter hearer :: "'agent"
    and favored rejected :: "'claim"
    and speaker :: "'teacher"
    and suggests :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'claim \<Rightarrow> bool"
    and wanted trueOf :: "'claim \<Rightarrow> bool"
    and teaches :: "'teacher \<Rightarrow> 'claim \<Rightarrow> bool"
    and chosen :: "'teacher \<Rightarrow> bool"
  assumes suggestion: "suggests tempter hearer favored"
    and desire: "wanted favored \<and> \<not> wanted rejected"
    and truths: "\<not> trueOf favored \<and> trueOf rejected"
    and teaching: "teaches speaker favored"
    and selection: "\<forall>t p. teaches t p \<longrightarrow> wanted p \<longrightarrow> chosen t"
  shows "(suggests tempter hearer favored \<and> wanted favored \<and> chosen speaker \<and> \<not> trueOf favored) \<and> (trueOf rejected \<and> \<not> wanted rejected) \<and> \<not> (\<forall>t p. chosen t \<longrightarrow> teaches t p \<longrightarrow> trueOf p)"
proof -
 note choice = selecting_teachers_only_for_agreement_with_a_preference_cannot_by_itself_establish_their_claim[where favored=favored and rejected=rejected and speaker=speaker and wanted=wanted and trueOf=trueOf and teaches=teaches and chosen=chosen, OF desire truths teaching selection]
 show ?thesis using choice suggestion desire by blast
qed

lemma a_witness_placed_in_view_of_others_can_answer_the_lamps_purpose_while_leaving_their_assent_open:
  fixes testimony :: "'witness"
    and receptive refractory :: "'reader"
    and offered :: "'witness \<Rightarrow> bool"
    and canConsult assents :: "'reader \<Rightarrow> 'witness \<Rightarrow> bool"
    and aimsAtDivinePraise aimsAtOwnPraise :: "'witness \<Rightarrow> bool"
  assumes publication: "offered testimony"
    and available: "\<forall>w r. offered w \<longrightarrow> canConsult r w"
    and response: "assents receptive testimony \<and> \<not> assents refractory testimony"
    and intention: "aimsAtDivinePraise testimony"
    and purpose: "\<forall>w. aimsAtDivinePraise w \<longrightarrow> \<not> aimsAtOwnPraise w"
  shows "(canConsult receptive testimony \<and> canConsult refractory testimony) \<and> (assents receptive testimony \<and> \<not> assents refractory testimony) \<and> receptive \<noteq> refractory \<and> \<not> (\<forall>r w. canConsult r w \<longrightarrow> assents r w) \<and> (offered testimony \<and> \<not> aimsAtOwnPraise testimony)"
using assms by metis

lemma the_smallness_of_the_widows_gift_does_not_show_that_she_kept_a_greater_share_of_her_livelihood:
  fixes widow affluent :: "'giver"
    and amount retained :: "'giver \<Rightarrow> nat"
    and fromNeed :: "'giver \<Rightarrow> bool"
  assumes coins: "amount widow < amount affluent"
    and means: "retained widow = 0 \<and> 0 < retained affluent"
    and need: "\<forall>p. retained p = 0 \<longrightarrow> fromNeed p"
  shows "(fromNeed widow \<and> amount widow < amount affluent \<and> retained widow < retained affluent) \<and> \<not> (\<forall>p q. amount p < amount q \<longrightarrow> retained q \<le> retained p)"
proof -
  have less: "retained widow < retained affluent" using means by simp
  show ?thesis using coins means need less not_le by blast
qed

lemma a_reason_to_hope_for_recompense_and_a_reason_to_fear_the_labor_can_belong_to_the_same_writer:
  fixes keeper writer :: "'person"
    and care labor :: "'work"
    and extra promised expects :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and difficult feared undertaken :: "'work \<Rightarrow> bool"
  assumes expenditure: "extra keeper care"
    and pledge: "\<forall>w. extra keeper w \<longrightarrow> promised keeper w"
    and figure: "promised keeper care \<longrightarrow> promised writer labor"
    and trust: "\<forall>p w. promised p w \<longrightarrow> expects p w"
    and burden: "difficult labor"
    and weakness: "\<forall>w. difficult w \<longrightarrow> feared w"
    and zeal: "\<forall>w. expects writer w \<longrightarrow> difficult w \<longrightarrow> undertaken w"
  shows "(expects writer labor \<and> feared labor \<and> undertaken labor) \<and> \<not> (\<forall>w. undertaken w \<longrightarrow> \<not> feared w)"
proof -
  have pay: "\<And>w. extra keeper w \<Longrightarrow> promised keeper w" using pledge by blast
  have rely: "\<And>p w. promised p w \<Longrightarrow> expects p w" using trust by blast
  have analogy: "promised keeper care \<Longrightarrow> promised writer labor" using figure by blast
  note hopes = the_samaritan_figure_supplies_a_ground_for_hope[where keeper=keeper and author=writer and care=care and labour=labor and extra=extra and promised=promised and expects=expects, OF expenditure pay analogy rely]
  show ?thesis using hopes burden weakness zeal by blast
qed

lemma an_outward_profession_can_survive_the_loss_of_the_conviction_it_appears_to_express:
  fixes speaker :: "'teacher"
    and profession error :: "'claim"
    and utters holds spreads :: "'teacher \<Rightarrow> 'claim \<Rightarrow> bool"
    and trueOf pleasing :: "'claim \<Rightarrow> bool"
  assumes confession: "utters speaker profession \<and> trueOf profession"
    and lost: "\<not> holds speaker profession"
    and preference: "pleasing error \<and> \<not> trueOf error"
    and instruction: "\<forall>p. pleasing p \<longrightarrow> utters speaker p"
    and transmission: "\<forall>p. utters speaker p \<longrightarrow> \<not> trueOf p \<longrightarrow> spreads speaker p"
  shows "(utters speaker profession \<and> \<not> holds speaker profession) \<and> (spreads speaker error \<and> error \<noteq> profession) \<and> \<not> (\<forall>p. utters speaker p \<longrightarrow> holds speaker p)"
using assms by blast

lemma exposing_an_error_can_interrupt_its_further_transmission_without_obliging_every_reader_to_assent:
  fixes error witness :: "'claim"
    and learner resistant :: "'reader"
    and exposed available :: "'claim \<Rightarrow> bool"
    and canTransmit accepts :: "'reader \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes intervention: "exposed error"
    and effect: "\<forall>p. exposed p \<longrightarrow> \<not> canTransmit learner p"
    and publication: "available witness"
    and reaction: "accepts learner witness \<and> \<not> accepts resistant witness"
  shows "(\<not> canTransmit learner error \<and> available witness) \<and> \<not> (\<forall>r p. available p \<longrightarrow> accepts r p) \<and> learner \<noteq> resistant"
using assms by blast

lemma adding_the_compilers_own_words_can_preserve_the_ground_received_from_an_earlier_authority:
  fixes source exposition :: "'text"
    and doctrine :: "'claim"
    and wording :: "'text \<Rightarrow> nat"
    and teaches :: "'text \<Rightarrow> 'claim \<Rightarrow> bool"
    and clarifies :: "'text \<Rightarrow> 'text \<Rightarrow> bool"
  assumes phrasing: "wording exposition \<noteq> wording source"
    and authority: "teaches source doctrine"
    and explanation: "clarifies exposition source"
    and preservation: "\<forall>p q c. clarifies p q \<longrightarrow> teaches q c \<longrightarrow> teaches p c"
  shows "(teaches source doctrine \<and> teaches exposition doctrine) \<and> exposition \<noteq> source \<and> \<not> (\<forall>p q. teaches p doctrine \<longrightarrow> teaches q doctrine \<longrightarrow> wording p = wording q)"
using assms by blast

lemma dispensing_with_a_search_of_the_original_volumes_can_preserve_access_to_the_cited_authority:
  fixes reader :: "'reader"
    and saying :: "'saying"
    and needs finds :: "'reader \<Rightarrow> 'saying \<Rightarrow> bool"
    and included :: "'saying \<Rightarrow> bool"
    and witness :: "'saying \<Rightarrow> 'witness"
    and cited :: "'witness \<Rightarrow> bool"
    and mustSearchVolumes :: "'reader \<Rightarrow> 'saying \<Rightarrow> bool"
  assumes need: "needs reader saying"
    and selection: "included saying"
    and access: "\<forall>r s. needs r s \<longrightarrow> included s \<longrightarrow> finds r s"
    and documentation: "\<forall>s. included s \<longrightarrow> cited (witness s)"
    and shortcut: "\<forall>r s. finds r s \<longrightarrow> cited (witness s) \<longrightarrow> \<not> mustSearchVolumes r s"
  shows "(finds reader saying \<and> cited (witness saying) \<and> \<not> mustSearchVolumes reader saying) \<and> \<not> (\<forall>r s. needs r s \<longrightarrow> mustSearchVolumes r s)"
using assms by blast

end
