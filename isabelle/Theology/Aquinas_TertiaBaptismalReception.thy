theory Aquinas_TertiaBaptismalReception
  imports Aquinas_TertiaBaptismalRite Lombard_Institution_And_Prefiguration_Arguments Lombard_Repentance_And_Undivided_Conversion_Arguments
begin

lemma the_need_for_incorporation_and_the_institution_of_baptism_ground_an_obligation:
  fixes person :: "'e"
    and needsUnionWithChrist baptismAppointedFor owesBaptism :: "'e \<Rightarrow> bool"
  assumes "needsUnionWithChrist person"
      "baptismAppointedFor person"
      "(\<forall> x. needsUnionWithChrist x \<longrightarrow> baptismAppointedFor x \<longrightarrow> owesBaptism x)"
  shows "owesBaptism person"
  using assms by blast

lemma want_of_the_rite_is_compatible_with_a_desire_that_unites_to_christ:
  fixes catechumen :: "'e"
    and hasWashing desiresInCharity unitedMentally :: "'e \<Rightarrow> bool"
  assumes "\<not> hasWashing catechumen"
      "desiresInCharity catechumen"
      "(\<forall> x. desiresInCharity x \<longrightarrow> unitedMentally x)"
  shows "unitedMentally catechumen \<and> \<not> hasWashing catechumen"
  using assms by blast

lemma a_reason_to_wait_for_instruction_depends_on_the_capacity_to_gain_it:
  fixes infant :: "'e"
    and delayForInstruction gainsInstructionByWaiting :: "'e \<Rightarrow> bool"
  assumes "\<not> gainsInstructionByWaiting infant"
      "(\<forall> x. delayForInstruction x \<longrightarrow> gainsInstructionByWaiting x)"
  shows "\<not> delayForInstruction infant"
  using assms by blast

lemma past_fault_and_a_present_resolution_to_persist_affect_reception_differently:
  fixes penitent persistent :: "'e"
    and pastFault renouncesFault firmInFault admitted :: "'e \<Rightarrow> bool"
  assumes "pastFault penitent \<and> renouncesFault penitent"
      "firmInFault persistent"
      "(\<forall> x. pastFault x \<longrightarrow> renouncesFault x \<longrightarrow> admitted x)"
      "(\<forall> x. firmInFault x \<longrightarrow> \<not> admitted x)"
  shows "admitted penitent \<and> \<not> admitted persistent"
  using assms by blast

lemma sufficient_satisfaction_through_christ_excludes_an_additional_penalty_as_a_price_of_baptism:
  fixes candidate :: "'e"
    and participatesInSatisfaction debtDischarged owesFurtherSatisfaction :: "'e \<Rightarrow> bool"
  assumes "participatesInSatisfaction candidate"
      "(\<forall> x. participatesInSatisfaction x \<longrightarrow> debtDischarged x)"
      "(\<forall> x. debtDischarged x \<longrightarrow> \<not> owesFurtherSatisfaction x)"
  shows "\<not> owesFurtherSatisfaction candidate"
  using assms by blast

lemma interior_acknowledgment_and_external_sacramental_confession_are_distinct_requirements:
  fixes candidate :: "'e"
    and interiorRepentance externalConfession requiredBefore :: "'e \<Rightarrow> bool"
  assumes "interiorRepentance candidate"
      "\<not> externalConfession candidate"
      "(\<forall> x. interiorRepentance x \<longrightarrow> requiredBefore x)"
  shows "requiredBefore candidate \<and> \<not> externalConfession candidate"
  using assms by blast

lemma voluntary_entry_by_an_adult_requires_intending_the_new_life:
  fixes adult :: "'e"
    and voluntaryRegeneration intendsNewLife expresslyRefuses :: "'e \<Rightarrow> bool"
  assumes "expresslyRefuses adult"
      "(\<forall> x. expresslyRefuses x \<longrightarrow> \<not> intendsNewLife x)"
      "(\<forall> x. voluntaryRegeneration x \<longrightarrow> intendsNewLife x)"
  shows "\<not> voluntaryRegeneration adult"
  using assms by blast

lemma baptismal_character_and_grace_have_different_recipient_conditions:
  fixes candidate :: "'e"
    and receivesCharacter rightFaith receivesGrace :: "'e \<Rightarrow> bool"
  assumes "receivesCharacter candidate"
      "\<not> rightFaith candidate"
      "(\<forall> x. receivesGrace x \<longrightarrow> rightFaith x)"
  shows "receivesCharacter candidate \<and> \<not> receivesGrace candidate"
  using assms by blast

lemma membership_in_christ_can_be_attributed_to_an_infant_without_a_personal_act_of_faith:
  fixes infant :: "'e"
    and baptizedInChurchFaith personallyProfesses memberOfChrist :: "'e \<Rightarrow> bool"
  assumes "baptizedInChurchFaith infant"
      "\<not> personallyProfesses infant"
      "(\<forall> x. baptizedInChurchFaith x \<longrightarrow> memberOfChrist x)"
  shows "memberOfChrist infant \<and> \<not> personallyProfesses infant"
  using assms by blast

lemma a_childs_capacity_for_personal_consent_changes_the_authority_at_issue:
  fixes young mature :: "'e"
    and canChoose parentalOpposition ownConsent :: "'e \<Rightarrow> bool"
  assumes "\<not> canChoose young \<and> parentalOpposition young"
      "canChoose mature \<and> ownConsent mature"
  shows "((\<exists> x. \<not> canChoose x \<and> parentalOpposition x)) \<and> ((\<exists> x. canChoose x \<and> ownConsent x))"
  using assms by blast

lemma the_washing_of_one_body_does_not_automatically_count_as_washing_another:
  fixes mother child :: "'e"
    and washed :: "'e \<Rightarrow> bool"
  assumes "washed mother"
      "\<not> washed child"
  shows "\<not> ((\<forall> x y. washed x \<longrightarrow> washed y))"
  using assms by blast

lemma a_previously_expressed_will_can_be_relevant_during_later_incapacity:
  fixes person :: "'e"
    and priorIntention presentlyAble evidenceOfConsent :: "'e \<Rightarrow> bool"
  assumes "priorIntention person"
      "\<not> presentlyAble person"
      "(\<forall> x. priorIntention x \<longrightarrow> evidenceOfConsent x)"
  shows "evidenceOfConsent person \<and> \<not> presentlyAble person"
  using assms by blast

lemma regeneration_removes_faults_belonging_to_the_life_left_behind:
  fixes baptized :: "'e"
    and priorFault :: "'f"
    and formerFault remitted :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and regenerates :: "'e \<Rightarrow> bool"
  assumes "regenerates baptized"
      "formerFault baptized priorFault"
      "(\<forall> x f. regenerates x \<longrightarrow> formerFault x f \<longrightarrow> remitted x f)"
  shows "remitted baptized priorFault"
  using assms by blast

lemma participation_in_full_satisfaction_leaves_no_unpaid_penal_debt_from_prior_faults:
  fixes owed credited :: "nat"
  assumes "credited = owed"
  shows "owed - credited = 0"
  using assms by simp

lemma a_future_bodily_effect_can_remain_pending_after_present_spiritual_regeneration:
  fixes recipient :: "'e"
    and regenerated nowPassible futureBodilyGlory :: "'e \<Rightarrow> bool"
  assumes "regenerated recipient"
      "nowPassible recipient"
      "(\<forall> x. regenerated x \<longrightarrow> futureBodilyGlory x)"
  shows "nowPassible recipient \<and> futureBodilyGlory recipient"
  using assms by blast

lemma membership_in_the_head_communicates_grace_and_virtues:
  fixes recipient :: "'e"
    and memberOfChrist receivesGrace receivesVirtues :: "'e \<Rightarrow> bool"
  assumes "memberOfChrist recipient"
      "(\<forall> x. memberOfChrist x \<longrightarrow> receivesGrace x \<and> receivesVirtues x)"
  shows "receivesGrace recipient \<and> receivesVirtues recipient"
  using assms by blast

lemma participation_in_the_head_has_an_intellectual_and_an_operative_fruit:
  fixes member :: "'e"
    and joinedToHead illumined disposedToWork :: "'e \<Rightarrow> bool"
  assumes "joinedToHead member"
      "(\<forall> x. joinedToHead x \<longrightarrow> illumined x \<and> disposedToWork x)"
  shows "illumined member \<and> disposedToWork member"
  using assms by blast

lemma having_an_infused_habit_need_not_imply_a_present_exercise:
  fixes infant :: "'e"
    and hasVirtuousHabit presentlyExercises :: "'e \<Rightarrow> bool"
  assumes "hasVirtuousHabit infant"
      "\<not> presentlyExercises infant"
  shows "\<not> ((\<forall> x. hasVirtuousHabit x \<longrightarrow> presentlyExercises x))"
  using assms by blast

lemma removing_both_fault_and_penal_debt_removes_the_specified_obstacle_to_entry:
  fixes candidate :: "'e"
    and fault debt obstructed :: "'e \<Rightarrow> bool"
  assumes "\<not> fault candidate"
      "\<not> debt candidate"
      "(\<forall> x. obstructed x \<longrightarrow> fault x \<or> debt x)"
  shows "\<not> obstructed candidate"
  using assms by blast

lemma equality_of_the_principal_effect_does_not_imply_equality_of_every_accompanying_gift:
  fixes first second :: "'e"
    and properEffect additionalGift :: "'e \<Rightarrow> 'f"
  assumes "properEffect first = properEffect second"
      "additionalGift first \<noteq> additionalGift second"
  shows "\<not> ((\<forall> x y. properEffect x = properEffect y \<longrightarrow> additionalGift x = additionalGift y))"
  using assms by blast

lemma a_will_opposed_to_the_effect_blocks_justification_in_the_recipient:
  fixes person :: "'e"
    and opposesEffect embracesEffect justifiedByBaptism :: "'e \<Rightarrow> bool"
  assumes "opposesEffect person"
      "(\<forall> x. opposesEffect x \<longrightarrow> \<not> embracesEffect x)"
      "(\<forall> x. justifiedByBaptism x \<longrightarrow> embracesEffect x)"
  shows "\<not> justifiedByBaptism person"
  using assms by blast

lemma a_persistent_character_allows_the_effect_to_follow_when_an_obstacle_ceases:
  fixes subject :: "'e"
    and retainsCharacter obstacle receivesEffect :: "'e \<Rightarrow> bool"
  assumes "retainsCharacter subject"
      "\<not> obstacle subject"
      "(\<forall> x. retainsCharacter x \<longrightarrow> \<not> obstacle x \<longrightarrow> receivesEffect x)"
  shows "receivesEffect subject"
  using assms by blast

lemma a_prospective_sign_of_faith_and_a_later_sacrament_can_have_one_object:
  fixes circumcision baptism christ :: "'e"
    and anticipates confesses :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "anticipates circumcision christ"
      "confesses baptism christ"
  shows "(\<exists> x. anticipates circumcision x \<and> confesses baptism x)"
  using assms by blast

lemma a_sign_of_faith_can_be_assigned_to_the_patron_of_the_promised_line:
  fixes abraham :: "'e"
    and exemplarOfFaith receivesPromise fittingRecipientOfSign :: "'e \<Rightarrow> bool"
  assumes "exemplarOfFaith abraham"
      "receivesPromise abraham"
      "(\<forall> x. exemplarOfFaith x \<longrightarrow> receivesPromise x \<longrightarrow> fittingRecipientOfSign x)"
  shows "fittingRecipientOfSign abraham"
  using assms by blast

lemma the_general_argument_for_the_rites_fittingness_depends_on_divine_institution:
  fixes rite :: "'e"
    and institutedByWisdom chosenAsSign fitting :: "'e \<Rightarrow> bool"
  assumes "institutedByWisdom rite"
      "chosenAsSign rite"
      "(\<forall> x. institutedByWisdom x \<longrightarrow> chosenAsSign x \<longrightarrow> fitting x)"
  shows "fitting rite"
  using assms by blast

lemma the_justification_associated_with_circumcision_can_be_mediated_by_faith:
  fixes recipient :: "'e"
    and professesFaithInFutureChrist receivesGrace instrumentInNewLawSense :: "'e \<Rightarrow> bool"
  assumes "professesFaithInFutureChrist recipient"
      "(\<forall> x. professesFaithInFutureChrist x \<longrightarrow> receivesGrace x)"
      "\<not> instrumentInNewLawSense recipient"
  shows "receivesGrace recipient \<and> \<not> instrumentInNewLawSense recipient"
  using assms by blast

lemma instruction_precedes_an_informed_profession_of_faith:
  fixes candidate :: "'e"
    and understandsFaith makesInformedProfession :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. makesInformedProfession x \<longrightarrow> understandsFaith x)"
      "\<not> understandsFaith candidate"
  shows "\<not> makesInformedProfession candidate"
  using assms by blast

lemma preparing_for_a_good_can_include_removing_an_obstacle_to_reception:
  fixes candidate :: "'e"
    and spiritualObstacle preparationClears readilyReceives :: "'e \<Rightarrow> bool"
  assumes "spiritualObstacle candidate"
      "preparationClears candidate"
      "(\<forall> x. spiritualObstacle x \<longrightarrow> preparationClears x \<longrightarrow> readilyReceives x)"
  shows "readilyReceives candidate"
  using assms by blast

lemma removal_of_an_impediment_can_be_an_effect_distinct_from_regeneration:
  fixes rite :: "'e"
    and removesObstacle directlyRegenerates :: "'e \<Rightarrow> bool"
  assumes "removesObstacle rite"
      "\<not> directlyRegenerates rite"
  shows "\<not> ((\<forall> x. removesObstacle x \<longrightarrow> directlyRegenerates x))"
  using assms by blast

lemma different_preparatory_offices_can_contribute_to_one_principal_ministry:
  fixes reader exorcist priest :: "'e"
    and preparesFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "preparesFor reader priest"
      "preparesFor exorcist priest"
  shows "(\<exists> x. preparesFor reader x \<and> preparesFor exorcist x)"
  using assms by blast

lemma remission_presupposes_grace_while_lombard_restricts_the_operative_help_attached_to_circumcision:
  fixes circ baptism :: "'rite"
    and remits masterAssists alreadyJust sealOnly augments receivesGrace :: "'rite \<Rightarrow> bool"
  assumes remission: "remits circ \<and> remits baptism"
    and assistance: "\<not> masterAssists circ \<and> masterAssists baptism"
    and abraham: "alreadyJust circ \<and> sealOnly circ"
    and christian: "alreadyJust baptism"
    and noIncrease: "\<forall>r. sealOnly r \<longrightarrow> \<not> augments r"
    and fullness: "\<forall>r. alreadyJust r \<longrightarrow> masterAssists r \<longrightarrow> augments r"
    and romans: "\<forall>r. remits r \<longrightarrow> receivesGrace r"
  shows "(remits circ \<and> receivesGrace circ) \<and> (\<not> masterAssists circ \<and> \<not> augments circ \<and> augments baptism) \<and> \<not> (\<forall>r. remits r \<longrightarrow> \<not> receivesGrace r)"
proof -
 note master = lombard_allows_the_already_just_to_receive_increase_at_baptism_while_abraham_receives_a_seal[where circ=circ and baptism=baptism and remits=remits and assists=masterAssists and alreadyJust=alreadyJust and sealOnly=sealOnly and augments=augments, OF remission assistance abraham christian noIncrease fullness]
 show ?thesis using master romans assistance by blast
qed

lemma the_qualification_for_glory_and_the_form_excluding_guilt_are_two_positive_effects_in_the_answer:
  fixes child :: "'person"
    and glory informing :: "'effect"
    and receivesEffect :: "'person \<Rightarrow> 'effect \<Rightarrow> bool"
    and positive :: "'effect \<Rightarrow> bool"
    and faultRemoved :: "'person \<Rightarrow> bool"
  assumes childGiven: "receivesEffect child glory"
    and finalEnd: "positive glory"
    and remission: "faultRemoved child"
    and formalOrder: "\<forall>p. faultRemoved p \<longrightarrow> receivesEffect p informing"
    and actuality: "positive informing"
  shows "(receivesEffect child glory \<and> positive glory) \<and> (receivesEffect child informing \<and> positive informing) \<and> \<not> (\<forall>e. receivesEffect child e \<longrightarrow> \<not> positive e)"
  using assms by blast

lemma even_the_least_charity_can_resist_each_mortal_temptation_against_the_restriction_once_held_by_aquinas:
  fixes person :: "'recipient"
    and hasGrace lovesGodAboveGain :: "'recipient \<Rightarrow> bool"
    and mortalTemptation :: "'choice \<Rightarrow> bool"
    and canPreferGod canResist :: "'recipient \<Rightarrow> 'choice \<Rightarrow> bool"
  assumes gift: "hasGrace person"
    and charity: "\<forall>p. hasGrace p \<longrightarrow> lovesGodAboveGain p"
    and preference: "\<forall>p x. lovesGodAboveGain p \<longrightarrow> mortalTemptation x \<longrightarrow> canPreferGod p x"
    and capacity: "\<forall>p x. canPreferGod p x \<longrightarrow> canResist p x"
  shows "lovesGodAboveGain person \<and> (\<forall>x. mortalTemptation x \<longrightarrow> canResist person x) \<and> \<not> (\<exists>x. mortalTemptation x \<and> \<not> canResist person x)"
  using assms by blast

lemma the_profession_of_the_future_passion_and_the_instrument_of_the_accomplished_passion_have_different_effects:
  fixes ancient later :: "'case"
    and professesFuture receivesGrace instrument character greaterAbundance :: "'case \<Rightarrow> bool"
  assumes profession: "professesFuture ancient"
    and oldMode: "\<not> instrument ancient"
    and faith: "\<forall>p. professesFuture p \<longrightarrow> receivesGrace p"
    and passion: "instrument later"
    and impression: "\<forall>p. instrument p \<longrightarrow> character p"
    and presence: "\<forall>p. instrument p \<longrightarrow> greaterAbundance p"
    and mark: "\<forall>p. character p \<longrightarrow> instrument p"
  shows "(receivesGrace ancient \<and> \<not> instrument ancient \<and> \<not> character ancient) \<and> (instrument later \<and> character later \<and> greaterAbundance later) \<and> \<not> (\<forall>p. receivesGrace p \<longrightarrow> character p)"
proof -
 note former = the_justification_associated_with_circumcision_can_be_mediated_by_faith[where recipient=ancient and professesFaithInFutureChrist=professesFuture and receivesGrace=receivesGrace and instrumentInNewLawSense=instrument, OF profession faith oldMode]
 show ?thesis using former passion impression presence mark by blast
qed

lemma the_seal_of_justice_already_possessed_and_the_purification_of_a_child_are_distinct_uses_of_the_quotation:
  fixes earlier later child :: "'stage"
    and justByFaith circumcised sealed instituted purified :: "'stage \<Rightarrow> bool"
  assumes abraham: "justByFaith earlier \<and> \<not> circumcised earlier"
    and laterRite: "circumcised later"
    and sealingRule: "\<forall>s. circumcised s \<longrightarrow> justByFaith earlier \<longrightarrow> sealed s"
    and infant: "circumcised child \<and> instituted child"
    and authority: "\<forall>s. circumcised s \<longrightarrow> instituted s \<longrightarrow> purified s"
  shows "(purified child \<and> sealed later) \<and> \<not> (\<forall>s. justByFaith s \<longrightarrow> circumcised s)"
proof -
 note order = abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had[where earlier=earlier and later=later and justByFaith=justByFaith and circumcised=circumcised and sealed=sealed, OF abraham laterRite sealingRule]
 show ?thesis using order infant authority by blast
qed

lemma the_barrier_common_to_human_nature_can_remain_after_personal_guilt_has_been_removed:
  fixes earlier baptized later :: "'person"
    and remedy cleansed rests awaiting entered beforePassion commonBarrier personalBarrier :: "'person \<Rightarrow> bool"
  assumes oldCase: "remedy earlier \<and> rests earlier"
    and healing: "\<forall>p. remedy p \<longrightarrow> cleansed p"
    and bosom: "\<forall>p. rests p \<longrightarrow> awaiting p"
    and expectation: "\<forall>p. awaiting p \<longrightarrow> \<not> entered p"
    and time: "beforePassion earlier \<and> beforePassion baptized"
    and common: "\<forall>p. beforePassion p \<longrightarrow> commonBarrier p"
    and closed: "\<forall>p. commonBarrier p \<longrightarrow> \<not> entered p"
    and personal: "\<forall>p. cleansed p \<longrightarrow> \<not> personalBarrier p"
    and hypothesis: "remedy later \<and> \<not> commonBarrier later"
    and entry: "\<forall>p. \<not> personalBarrier p \<longrightarrow> \<not> commonBarrier p \<longrightarrow> entered p"
  shows "(cleansed earlier \<and> \<not> personalBarrier earlier \<and> commonBarrier earlier \<and> \<not> entered earlier) \<and> \<not> entered baptized \<and> entered later"
proof -
 note waiting = bedes_expectant_rest_distinguishes_remission_from_immediate_entrance_into_heaven[where earlier=earlier and remedy=remedy and cleansed=cleansed and rested=rests and awaiting=awaiting and entered=entered, OF oldCase healing bosom expectation]
 show ?thesis using waiting healing time common closed personal hypothesis entry by blast
qed

lemma the_argument_from_galatians_requires_identifying_remission_at_the_sign_with_justice_from_the_law_itself:
  fixes circ :: "'rite"
    and legal signRemits lawJustifies :: "'rite \<Rightarrow> bool"
    and deathSuperfluous :: "bool"
  assumes command: "legal circ"
    and transfer: "\<forall>r. legal r \<longrightarrow> signRemits r \<longrightarrow> lawJustifies r"
    and paul: "\<forall>r. lawJustifies r \<longrightarrow> deathSuperfluous"
    and passion: "\<not> deathSuperfluous"
  shows "\<not> lawJustifies circ \<and> \<not> signRemits circ"
  using assms by blast

lemma the_unchanged_strength_of_faith_excludes_a_new_sign_only_if_profession_can_add_no_obligation:
  fixes earlier later :: "'age"
    and faithSuffices signRequired :: "'age \<Rightarrow> bool"
  assumes gregory: "faithSuffices earlier"
    and continuity: "faithSuffices earlier \<longrightarrow> faithSuffices later"
    and exclusion: "\<forall>s. faithSuffices s \<longrightarrow> \<not> signRequired s"
  shows "faithSuffices later \<and> \<not> signRequired later"
  using assms by blast

lemma the_wilderness_argument_requires_the_necessity_of_the_rite_even_for_an_excused_omission:
  fixes wilderness earlyChild :: "'person"
    and omitted died barred :: "'person \<Rightarrow> bool"
    and riteRemits :: "bool"
  assumes cases: "omitted wilderness \<and> died wilderness \<and> omitted earlyChild \<and> died earlyChild"
    and exclusivity: "riteRemits \<longrightarrow> (\<forall>p. omitted p \<longrightarrow> died p \<longrightarrow> barred p)"
    and rejection: "\<not> (barred wilderness \<and> barred earlyChild)"
  shows "\<not> riteRemits"
  using assms by blast

lemma the_argument_from_the_closed_gate_requires_identifying_every_barrier_with_the_persons_unforgiven_fault:
  fixes ancient :: "'person"
    and barred guilty pardoned :: "'person \<Rightarrow> bool"
  assumes priorPassion: "barred ancient"
    and allPersonal: "\<forall>p. barred p \<longrightarrow> guilty p"
    and opposition: "\<forall>p. pardoned p \<longrightarrow> \<not> guilty p"
  shows "guilty ancient \<and> \<not> pardoned ancient"
  using assms by blast

lemma the_half_pardon_objection_needs_a_further_inference_from_silence_about_actual_faults:
  fixes penitent adult :: "'person"
    and reserved :: "'fault"
    and intendsToPersist pardoned :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and atEnmity hasCharity actualRemitted originalRemitted recorded :: "'person \<Rightarrow> bool"
  assumes retention: "intendsToPersist penitent reserved"
    and opposition: "\<forall>p f. intendsToPersist p f \<longrightarrow> atEnmity p"
    and incompatible: "\<forall>p. atEnmity p \<longrightarrow> \<not> hasCharity p"
    and reconciliation: "\<forall>p f. pardoned p f \<longrightarrow> hasCharity p"
    and integral: "\<forall>p. originalRemitted p \<longrightarrow> actualRemitted p"
    and silence: "\<not> recorded adult"
    and completeness: "\<forall>p. actualRemitted p \<longrightarrow> recorded p"
  shows "(\<not> hasCharity penitent \<and> (\<forall>f. \<not> pardoned penitent f)) \<and> \<not> originalRemitted adult"
proof -
 note reservation = deliberately_retaining_a_grave_offense_conflicts_with_the_charity_required_for_pardon_of_another[where penitent=penitent and reserved=reserved and intendsToPersist=intendsToPersist and pardoned=pardoned and atEnmity=atEnmity and hasCharity=hasCharity, OF retention opposition incompatible reconciliation]
 show ?thesis using reservation integral silence completeness by blast
qed

lemma a_profession_of_faith_in_the_passion_receives_grace_without_making_christs_death_superfluous:
  fixes recipient :: "'person"
    and professes receivesGrace newInstrument independentlyOfPassion :: "'person \<Rightarrow> bool"
    and deathSuperfluous :: "bool"
  assumes faith: "professes recipient"
    and gift: "\<forall>p. professes p \<longrightarrow> receivesGrace p"
    and former: "\<not> newInstrument recipient"
    and dependence: "\<forall>p. professes p \<longrightarrow> \<not> independentlyOfPassion p"
    and passion: "\<not> deathSuperfluous"
  shows "(receivesGrace recipient \<and> \<not> independentlyOfPassion recipient) \<and> \<not> (\<forall>p. receivesGrace p \<longrightarrow> deathSuperfluous)"
proof -
 note earlier = the_justification_associated_with_circumcision_can_be_mediated_by_faith[where recipient=recipient and professesFaithInFutureChrist=professes and receivesGrace=receivesGrace and instrumentInNewLawSense=newInstrument, OF faith gift former]
 show ?thesis using earlier dependence faith passion by blast
qed

lemma a_later_obligation_to_profess_faith_is_consistent_with_the_power_of_faith_before_institution:
  fixes early later :: "'case"
    and remedy circumcised instituted publicCommunity signRequired professes grace :: "'case \<Rightarrow> bool"
  assumes child: "remedy early"
    and prior: "\<not> instituted early"
    and rite: "\<forall>p. circumcised p \<longrightarrow> instituted p"
    and earlyFaith: "professes early"
    and laterFaith: "professes later"
    and power: "\<forall>p. professes p \<longrightarrow> grace p"
    and worship: "publicCommunity later \<and> \<not> publicCommunity early"
    and publicRule: "\<forall>p. signRequired p \<longleftrightarrow> publicCommunity p"
  shows "(\<exists>p. remedy p \<and> \<not> circumcised p) \<and> (grace early \<and> \<not> signRequired early) \<and> (grace later \<and> signRequired later)"
proof -
 note earlier = a_remedy_before_circumcision_exceeds_the_later_rite[where early=early and hasRemedy=remedy and circumcised=circumcised and riteInstituted=instituted, OF child prior rite]
 show ?thesis using earlier power earlyFaith laterFaith worship publicRule by blast
qed

lemma an_excused_wilderness_omission_and_a_contemptuous_omission_differ_even_when_the_outward_rite_is_absent:
  fixes wilderness contemptuous :: "'person"
    and omits uncertainDeparture apart contempt excused disobedient :: "'person \<Rightarrow> bool"
  assumes camp: "omits wilderness \<and> uncertainDeparture wilderness \<and> apart wilderness \<and> \<not> contempt wilderness"
    and reason: "\<forall>p. omits p \<longrightarrow> uncertainDeparture p \<longrightarrow> apart p \<longrightarrow> \<not> contempt p \<longrightarrow> excused p"
    and other: "omits contemptuous \<and> contempt contemptuous"
    and fault: "\<forall>p. omits p \<longrightarrow> contempt p \<longrightarrow> disobedient p"
    and innocent: "\<forall>p. excused p \<longrightarrow> \<not> disobedient p"
  shows "(omits wilderness \<and> \<not> disobedient wilderness) \<and> (omits contemptuous \<and> disobedient contemptuous) \<and> \<not> (\<forall>p. omits p \<longrightarrow> disobedient p)"
  using assms by blast

lemma the_conjecture_about_deaths_in_the_desert_is_unnecessary_to_the_fallback_for_children_before_the_eighth_day:
  fixes earlyChild :: "'person"
    and beforeEighth uncircumcisedDied earlierProvision :: "'person \<Rightarrow> bool"
  assumes early: "beforeEighth earlyChild"
    and childRule: "\<forall>p. beforeEighth p \<longrightarrow> earlierProvision p"
    and fallback: "\<forall>p. uncircumcisedDied p \<longrightarrow> earlierProvision p"
  shows "earlierProvision earlyChild \<and> ((\<exists>p. uncircumcisedDied p) \<longrightarrow> (\<exists>p. uncircumcisedDied p \<and> earlierProvision p))"
  using assms by blast

lemma the_remission_of_actual_and_original_faults_in_an_adult_does_not_remove_every_penal_debt_in_circumcision:
  fixes oldCase baptism :: "'case"
    and originalRemoved actualRemoved penaltyRemains fullPenalRelease :: "'case \<Rightarrow> bool"
  assumes ancient: "originalRemoved oldCase \<and> actualRemoved oldCase"
    and limitation: "penaltyRemains oldCase"
    and newRite: "fullPenalRelease baptism"
    and release: "\<forall>p. fullPenalRelease p \<longrightarrow> \<not> penaltyRemains p"
  shows "(originalRemoved oldCase \<and> actualRemoved oldCase \<and> \<not> fullPenalRelease oldCase) \<and> \<not> penaltyRemains baptism \<and> \<not> (\<forall>p. originalRemoved p \<longrightarrow> actualRemoved p \<longrightarrow> fullPenalRelease p)"
  using assms by blast

end
