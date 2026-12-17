theory Lombard_Captivity_And_Agents_Of_Redemption_Arguments
  imports Lombard_Two_Wills_And_Merit_Arguments
begin

lemma remission_breaks_captivity_grounded_in_debt_without_removing_all_temporal_suffering:
  fixes believer :: "'person"
    and remitted debt captive suffers :: "'person \<Rightarrow> bool"
  assumes pardon: "remitted believer"
    and release: "\<forall>p. remitted p \<longrightarrow> \<not> debt p"
    and title: "\<forall>p. captive p \<longrightarrow> debt p"
    and temporal: "suffers believer"
  shows "(\<not> captive believer \<and> suffers believer) \<and> \<not> (\<forall>p. remitted p \<longrightarrow> \<not> suffers p)"
  using assms by metis

lemma reconciliation_can_end_human_enmity_while_divine_love_precedes_and_survives_it:
  fixes before after :: "'time"
    and loved sinful hostile reconciled :: "'time \<Rightarrow> bool"
  assumes charity: "\<forall>t. loved t"
    and old: "sinful before"
    and enmity: "\<forall>t. sinful t \<longrightarrow> hostile t"
    and remission: "reconciled after"
    and peace: "\<forall>t. reconciled t \<longrightarrow> \<not> hostile t"
  shows "(loved before \<and> hostile before) \<and> (loved after \<and> \<not> hostile after)"
  using assms by metis

lemma just_permission_of_a_captivity_does_not_give_the_captor_a_just_claim:
  fixes captivity :: "'case"
    and deserved permitted wrongsCaptive justTitle :: "'case \<Rightarrow> bool"
  assumes culpability: "deserved captivity"
    and government: "\<forall>c. deserved c \<longrightarrow> permitted c"
    and fraud: "wrongsCaptive captivity"
    and right: "\<forall>c. justTitle c \<longrightarrow> \<not> wrongsCaptive c"
  shows "(permitted captivity \<and> \<not> justTitle captivity) \<and> \<not> (\<forall>c. permitted c \<longrightarrow> justTitle c)"
  using assms by metis

lemma the_betrayal_and_the_passion_can_differ_although_the_betrayal_brings_about_the_passion:
  fixes passion fault :: "'action"
    and occurs positiveWill prevents authors permits :: "'action \<Rightarrow> bool"
    and brings :: "'action \<Rightarrow> 'action \<Rightarrow> bool"
  assumes redemption: "positiveWill passion"
    and actual: "occurs fault"
    and notAuthor: "\<not> authors fault"
    and creation: "\<forall>a. positiveWill a \<longrightarrow> authors a"
    and prevention: "\<forall>a. prevents a \<longrightarrow> \<not> occurs a"
    and permission: "permits fault"
    and outcome: "brings fault passion"
  shows "(brings fault passion \<and> passion \<noteq> fault) \<and> \<not> (\<forall>x y. brings x y \<longrightarrow> positiveWill y \<longrightarrow> positiveWill x)"
proof -
  have distinct: "positiveWill passion \<and> \<not> positiveWill fault \<and> passion \<noteq> fault"
    by (rule willing_the_redemptive_passion_does_not_include_willing_the_culpable_act[where passion=passion and fault=fault and occurs=occurs and positiveWill=positiveWill and prevents=prevents and authors=authors and permits=permits, OF redemption actual notAuthor creation prevention permission])
  show ?thesis using distinct outcome by blast
qed

lemma mortality_and_justice_give_distinct_respects_of_likeness_to_the_mediators_two_extremes:
  fixes assumedHumanity mortalSinner divineNature :: "'profile"
    and mortal just :: "'profile \<Rightarrow> bool"
  assumes mediator: "mortal assumedHumanity \<and> just assumedHumanity"
    and human: "mortal mortalSinner \<and> \<not> just mortalSinner"
    and divine: "\<not> mortal divineNature \<and> just divineNature"
  shows "assumedHumanity \<noteq> mortalSinner \<and> assumedHumanity \<noteq> divineNature \<and> (\<exists>p. mortal p \<and> just p)"
  using assms by metis

lemma universal_sufficiency_and_delimited_efficacy_of_the_offering_have_different_scopes:
  fixes outside :: "'person"
    and sufficient effective elect :: "'person \<Rightarrow> bool"
  assumes price: "\<forall>p. sufficient p"
    and fruit: "\<forall>p. effective p \<longleftrightarrow> elect p"
    and outsideElect: "\<not> elect outside"
  shows "(\<forall>p. elect p \<longrightarrow> effective p \<and> sufficient p) \<and> (\<exists>p. sufficient p \<and> \<not> effective p)"
  using assms by metis

lemma the_just_mode_of_victory_requires_a_human_victor_and_the_divine_work_of_preserving_him:
  fixes christ :: "'victor"
    and justVictory human subjectToSin divinelyKept :: "'victor \<Rightarrow> bool"
  assumes victory: "justVictory christ"
    and justice: "\<forall>x. justVictory x \<longrightarrow> human x"
    and defeatOfBondage: "\<forall>x. justVictory x \<longrightarrow> \<not> subjectToSin x"
    and withoutProtection: "\<forall>x. human x \<longrightarrow> \<not> divinelyKept x \<longrightarrow> subjectToSin x"
  shows "human christ \<and> \<not> subjectToSin christ \<and> divinelyKept christ"
  using assms by metis

lemma the_captive_and_captor_depend_on_one_giver_of_life_even_during_the_permitted_captivity:
  fixes human captor :: "'being"
    and alive underGovernance underCaptor :: "'being \<Rightarrow> bool"
  assumes life: "alive human"
    and captorLives: "alive captor"
    and vivifier: "\<forall>b. alive b \<longrightarrow> underGovernance b"
    and captivity: "underCaptor human"
  shows "(underGovernance human \<and> underGovernance captor) \<and> \<not> (\<forall>b. underCaptor b \<longrightarrow> \<not> underGovernance b)"
  using assms by metis

lemma another_possible_means_of_liberation_is_compatible_with_the_special_fittingness_of_the_chosen_means:
  fixes chosen alternative :: "'means"
    and canLiberate showsLove :: "'means \<Rightarrow> bool"
    and fitness :: "'means \<Rightarrow> nat"
  assumes chosenMeans: "canLiberate chosen"
    and otherMeans: "canLiberate alternative"
    and difference: "chosen \<noteq> alternative"
    and manifestation: "showsLove chosen"
    and comparison: "\<forall>m. canLiberate m \<longrightarrow> fitness m \<le> fitness chosen"
  shows "(showsLove chosen \<and> canLiberate chosen) \<and> (\<exists>m. canLiberate m \<and> m \<noteq> chosen \<and> fitness m \<le> fitness chosen) \<and> \<not> (\<forall>m. canLiberate m \<longrightarrow> m = chosen)"
  using assms by metis

lemma the_words_identity_of_divinity_with_the_father_excludes_a_mediation_between_two_distinct_deities:
  fixes father word :: "'person"
    and divinity :: "'person \<Rightarrow> 'nature"
    and mediatesBetween :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes one: "divinity father = divinity word"
    and extremes: "\<forall>a b. mediatesBetween a b \<longrightarrow> a \<noteq> b"
  shows "\<not> mediatesBetween (divinity word) (divinity father) \<and> \<not> mediatesBetween (divinity father) (divinity word)"
  using assms by metis

lemma the_raised_serpent_and_the_crucified_one_share_a_pattern_of_looking_while_their_promised_benefits_differ:
  fixes wilderness passion :: "'case"
    and bronze giver :: "'object"
    and temporal eternal :: "'benefit"
    and promised :: "'case \<Rightarrow> 'benefit"
    and signSeen principalHealer :: "'case \<Rightarrow> 'object"
    and lookingToWhatIsRaised :: "'case \<Rightarrow> bool"
  assumes israel: "lookingToWhatIsRaised wilderness"
    and faith: "lookingToWhatIsRaised passion"
    and oldGift: "promised wilderness = temporal"
    and newGift: "promised passion = eternal"
    and duration: "temporal \<noteq> eternal"
    and seen: "signSeen wilderness = bronze"
    and saved: "principalHealer wilderness = giver"
    and source: "bronze \<noteq> giver"
  shows "(lookingToWhatIsRaised wilderness \<and> lookingToWhatIsRaised passion \<and> promised wilderness \<noteq> promised passion) \<and> signSeen wilderness \<noteq> principalHealer wilderness \<and> \<not> (\<forall>x y. lookingToWhatIsRaised x \<longrightarrow> lookingToWhatIsRaised y \<longrightarrow> promised x = promised y) \<and> \<not> (\<forall>x. lookingToWhatIsRaised x \<longrightarrow> signSeen x = principalHealer x)"
proof -
 have different: "promised wilderness \<noteq> promised passion" using oldGift newGift duration by simp
 have separate: "signSeen wilderness \<noteq> principalHealer wilderness" using seen saved source by simp
 show ?thesis using israel faith different separate by blast
qed

lemma peters_refusal_to_yield_before_the_council_shows_that_a_permitted_trial_need_not_repeat_his_denial:
  fixes courtyard council :: "'trial"
    and pressured consentsToDenial guiltyOfYielding denies :: "'trial \<Rightarrow> bool"
  assumes firstPressure: "pressured courtyard"
    and firstDenial: "denies courtyard"
    and yielded: "\<forall>t. denies t \<longrightarrow> consentsToDenial t"
    and secondPressure: "pressured council"
    and steadfast: "\<not> consentsToDenial council"
    and assent: "\<forall>t. guiltyOfYielding t \<longrightarrow> consentsToDenial t"
  shows "(pressured courtyard \<and> consentsToDenial courtyard) \<and> (pressured council \<and> \<not> denies council \<and> \<not> guiltyOfYielding council) \<and> courtyard \<noteq> council \<and> \<not> (\<forall>t. pressured t \<longrightarrow> guiltyOfYielding t)"
proof -
 note later = an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=council and suggested=pressured and consents=consentsToDenial and guiltyOfAssent=guiltyOfYielding, OF secondPressure steadfast assent]
 have first: "consentsToDenial courtyard" using yielded firstDenial by blast
 have no: "\<not> denies council" using yielded steadfast by blast
 have distinct: "courtyard \<noteq> council" using first steadfast by auto
 show ?thesis using firstPressure first secondPressure no later distinct by blast
qed

lemma the_release_of_the_debtors_and_the_death_of_the_innocent_do_not_make_his_personal_debt_the_ground_of_either:
  fixes christ believer :: "'person"
    and owesDeath suffersDeath voluntarilyDies remitted outstanding held suffers :: "'person \<Rightarrow> bool"
  assumes innocent: "\<not> owesDeath christ"
    and obedience: "voluntarilyDies christ"
    and death: "\<forall>p. voluntarilyDies p \<longrightarrow> suffersDeath p"
    and forgiven: "remitted believer"
    and cancels: "\<forall>p. remitted p \<longrightarrow> \<not> outstanding p"
    and chain: "\<forall>p. held p \<longrightarrow> outstanding p"
    and affliction: "suffers believer"
  shows "(suffersDeath christ \<and> voluntarilyDies christ \<and> \<not> owesDeath christ) \<and> (\<not> outstanding believer \<and> \<not> held believer \<and> suffers believer) \<and> \<not> (\<forall>p. suffersDeath p \<longrightarrow> owesDeath p) \<and> \<not> (\<forall>p. remitted p \<longrightarrow> \<not> suffers p)"
proof -
 note freed = remission_breaks_captivity_grounded_in_debt_without_removing_all_temporal_suffering[where believer=believer and remitted=remitted and debt=outstanding and captive=held and suffers=suffers, OF forgiven cancels chain affliction]
 have dies: "suffersDeath christ" using obedience death by blast
 have clear: "\<not> outstanding believer" using forgiven cancels by blast
 show ?thesis using dies obedience innocent freed clear by blast
qed

lemma a_surviving_inclination_without_consent_can_coexist_with_release_from_its_rule_before_the_body_is_redeemed:
  fixes before present final :: "'stage"
    and strength :: "'stage \<Rightarrow> nat"
    and liable consents reigns mortal :: "'stage \<Rightarrow> bool"
  assumes weakened: "strength present < strength before"
    and residual: "0 < strength present"
    and release: "\<not> liable present"
    and resists: "\<not> consents present"
    and rule: "\<forall>t. reigns t \<longrightarrow> consents t"
    and now: "mortal present"
    and last: "\<not> mortal final"
  shows "(strength present \<noteq> 0 \<and> \<not> liable present \<and> \<not> reigns present) \<and> (mortal present \<and> present \<noteq> final) \<and> \<not> (\<forall>t. strength t \<noteq> 0 \<longrightarrow> reigns t) \<and> \<not> (\<forall>t. \<not> reigns t \<longrightarrow> \<not> mortal t)"
proof -
 note earlier = release_of_liability_and_a_weakened_inclination_do_not_require_extinction[where before=before and after=present and strength=strength and liable=liable, OF weakened residual release]
 have freedom: "\<not> reigns present" using rule resists by blast
 have different: "present \<noteq> final" using now last by blast
 show ?thesis using earlier freedom now different by blast
qed

lemma the_full_release_of_baptismal_satisfaction_and_the_assisted_satisfaction_of_penance_do_not_remove_present_mortality:
  fixes baptized penitent :: "'case"
    and pardoned owes held mortal contribution sufficient :: "'case \<Rightarrow> bool"
    and assessed outstanding :: "'case \<Rightarrow> nat"
  assumes baptism: "pardoned baptized"
    and remission: "\<forall>x. pardoned x \<longrightarrow> \<not> owes x"
    and claim: "\<forall>x. held x \<longrightarrow> owes x"
    and present: "mortal baptized"
    and cleared: "outstanding baptized = 0"
    and lessened: "outstanding penitent < assessed penitent"
    and effective: "sufficient penitent"
    and needed: "\<forall>x. sufficient x \<longrightarrow> contribution x"
  shows "(\<not> held baptized \<and> mortal baptized \<and> outstanding baptized = 0) \<and> (outstanding penitent < assessed penitent \<and> contribution penitent) \<and> \<not> (\<forall>x. outstanding x = 0 \<longrightarrow> \<not> mortal x) \<and> \<not> (\<exists>x. sufficient x \<and> \<not> contribution x)"
proof -
 note freed = remission_breaks_captivity_grounded_in_debt_without_removing_all_temporal_suffering[where believer=baptized and remitted=pardoned and debt=owes and captive=held and suffers=mortal, OF baptism remission claim present]
 show ?thesis using freed cleared lessened effective needed by blast
qed

lemma the_fathers_could_have_forgiveness_of_every_fault_before_they_received_both_effects_of_pardon:
  fixes waiting admitted :: "'stage"
    and pardoned :: "'stage \<Rightarrow> 'fault \<Rightarrow> bool"
    and suffersActual seesGod fullEffect :: "'stage \<Rightarrow> bool"
  assumes forgiven: "\<forall>f. pardoned waiting f"
    and free: "\<not> suffersActual waiting"
    and deferred: "\<not> seesGod waiting"
    and sight: "seesGod admitted"
    and rest: "\<not> suffersActual admitted"
    and two: "\<forall>t. fullEffect t \<longleftrightarrow> \<not> suffersActual t \<and> seesGod t"
  shows "(\<forall>f. pardoned waiting f) \<and> (\<not> suffersActual waiting \<and> \<not> fullEffect waiting) \<and> (fullEffect admitted \<and> waiting \<noteq> admitted) \<and> \<not> (\<forall>t. (\<forall>f. pardoned t f) \<longrightarrow> fullEffect t)"
proof -
 have incomplete: "\<not> fullEffect waiting" using two deferred by blast
 have complete: "fullEffect admitted" using two rest sight by blast
 have stages: "waiting \<noteq> admitted" using deferred sight by blast
 show ?thesis using forgiven free incomplete complete stages by blast
qed

lemma jobs_wish_describes_the_needed_office_while_the_pauline_identification_supplies_the_one_who_fills_it:
  fixes christ :: "'person"
    and arbiter makesPeace :: "'person \<Rightarrow> bool"
    and wishesForArbiter :: "bool"
  assumes wish: "wishesForArbiter"
    and paul: "arbiter christ"
    and one: "\<forall>p. arbiter p \<longrightarrow> p = christ"
    and office: "\<forall>p. arbiter p \<longrightarrow> makesPeace p"
  shows "(wishesForArbiter \<and> makesPeace christ \<and> (\<forall>p. arbiter p \<longrightarrow> makesPeace p \<and> p = christ)) \<and> \<not> (\<forall>description::'person \<Rightarrow> bool. wishesForArbiter \<longrightarrow> (\<exists>x. description x))"
proof -
 have empty: "\<not> (\<forall>description::'person \<Rightarrow> bool. wishesForArbiter \<longrightarrow> (\<exists>x. description x))"
 proof
   assume all: "\<forall>description::'person \<Rightarrow> bool. wishesForArbiter \<longrightarrow> (\<exists>x::'person. description x)"
   have vacuous: "wishesForArbiter \<longrightarrow> (\<exists>x::'person. False)" by (rule spec[OF all, of "\<lambda>x::'person. False"])
   show False using wish vacuous by simp
 qed
 show ?thesis using empty wish paul one office by blast
qed

lemma reconciliation_by_the_remission_of_fault_changes_the_hostility_arising_from_the_persons_work_while_the_created_good_is_loved:
  fixes before after :: "'time"
    and work fault :: "'aspect"
    and made :: "'aspect \<Rightarrow> bool"
    and cherished repugnant :: "'time \<Rightarrow> 'aspect \<Rightarrow> bool"
    and sinful hostile reconciled :: "'time \<Rightarrow> bool"
  assumes creation: "made work"
    and love: "\<forall>t x. made x \<longrightarrow> cherished t x"
    and sin: "sinful before"
    and offense: "\<forall>t. sinful t \<longrightarrow> repugnant t fault \<and> hostile t"
    and mercy: "reconciled after"
    and peace: "\<forall>t. reconciled t \<longrightarrow> \<not> repugnant t fault \<and> \<not> hostile t"
    and unspoilt: "\<forall>t. \<not> repugnant t work"
  shows "(cherished before work \<and> repugnant before fault \<and> work \<noteq> fault) \<and> (cherished after work \<and> \<not> repugnant after fault) \<and> (hostile before \<and> \<not> hostile after) \<and> \<not> (\<forall>t. hostile t \<longrightarrow> \<not> cherished t work)"
proof -
 have priorLove: "\<forall>t. cherished t work" using creation love by blast
 have hostility: "\<forall>t. sinful t \<longrightarrow> hostile t" and pacified: "\<forall>t. reconciled t \<longrightarrow> \<not> hostile t" using offense peace by blast+
 note stages = reconciliation_can_end_human_enmity_while_divine_love_precedes_and_survives_it[where before=before and after=after and loved="\<lambda>t. cherished t work" and sinful=sinful and hostile=hostile and reconciled=reconciled, OF priorLove sin hostility mercy pacified]
 show ?thesis using stages offense sin peace mercy unspoilt by metis
qed

lemma the_shared_power_of_reconciling_and_the_personal_performance_of_obedience_account_for_two_uses_of_redeemer:
  fixes father son spirit :: "'person"
    and power obedient incarnate mediates calledByPower proper :: "'person \<Rightarrow> bool"
  assumes common: "power father \<and> power son \<and> power spirit"
    and onlySon: "\<forall>p. obedient p \<longleftrightarrow> p = son"
    and bodily: "\<not> incarnate father"
    and office: "\<forall>p. mediates p \<longrightarrow> incarnate p"
    and usage: "\<forall>p. power p \<longrightarrow> calledByPower p"
    and properUse: "\<forall>p. proper p \<longleftrightarrow> (power p \<and> obedient p)"
    and different: "father \<noteq> son \<and> spirit \<noteq> son"
  shows "(calledByPower father \<and> calledByPower spirit \<and> proper son) \<and> (\<not> proper father \<and> \<not> proper spirit \<and> (\<forall>p. proper p \<longrightarrow> p = son)) \<and> (\<exists>p. power p \<and> \<not> mediates p)"
proof -
 note counterexample = common_power_and_singular_mediation[where father=father and redeemingPower=power and mediates=mediates and incarnate=incarnate, OF conjunct1[OF common] bodily office]
 show ?thesis using common onlySon usage properUse different counterexample by blast
qed

lemma the_two_natures_joined_in_the_mediator_precede_the_believers_reconciliation_in_the_argument_against_eutyches:
  fixes son :: "'person"
    and human divine :: "'nature"
    and bears :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and joinedIn :: "'person \<Rightarrow> 'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and believes loves imitates healed reconciled :: "'person \<Rightarrow> bool"
  assumes mediation: "joinedIn son human divine"
    and union: "\<forall>p h d. joinedIn p h d \<longrightarrow> bears p h \<and> bears p d"
    and grounds: "human \<noteq> divine"
    and reception: "\<forall>p. believes p \<longrightarrow> loves p \<longrightarrow> imitates p \<longrightarrow> healed p"
    and restoration: "\<forall>p. joinedIn son human divine \<longrightarrow> healed p \<longrightarrow> reconciled p"
  shows "(bears son human \<and> bears son divine \<and> \<not> (\<forall>n m. bears son n \<longrightarrow> bears son m \<longrightarrow> n = m)) \<and> (\<forall>p. believes p \<longrightarrow> loves p \<longrightarrow> imitates p \<longrightarrow> healed p \<and> reconciled p)"
  using assms by metis

end
