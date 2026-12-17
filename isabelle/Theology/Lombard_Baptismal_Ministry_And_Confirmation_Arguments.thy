theory Lombard_Baptismal_Ministry_And_Confirmation_Arguments
  imports Lombard_Baptismal_Form_And_Reception_Arguments
begin

lemma one_principal_gives_equal_sacramental_quality_through_unequal_ministers:
  fixes firstAct secondAct :: "'act"
    and christ :: "'agent"
    and principal minister :: "'act \<Rightarrow> 'agent"
    and sacramental :: "'act \<Rightarrow> 'quality"
    and sourceQuality :: "'agent \<Rightarrow> 'quality"
  assumes one: "principal firstAct = christ"
    and two: "principal secondAct = christ"
    and unequal: "minister firstAct \<noteq> minister secondAct"
    and derivation: "\<forall>a. sacramental a = sourceQuality (principal a)"
  shows "sacramental firstAct = sacramental secondAct \<and> minister firstAct \<noteq> minister secondAct"
  using assms by metis

lemma a_created_ministerial_capacity_to_cleanse_does_not_require_identity_with_the_divine_power:
  fixes delegated divine :: "'power"
    and created subordinate independent :: "'power \<Rightarrow> bool"
  assumes creaturely: "created delegated"
    and instrumental: "subordinate delegated"
    and uncreated: "\<not> created divine"
    and dependence: "\<forall>x. subordinate x \<longrightarrow> \<not> independent x"
  shows "delegated \<noteq> divine \<and> \<not> independent delegated"
  using assms by metis

lemma a_valid_rite_precludes_rebaptism_even_where_reconciliation_is_still_required:
  fixes returning :: "'person"
    and christForm valid alienated reconcile baptizeAgain :: "'person \<Rightarrow> bool"
  assumes form: "christForm returning"
    and separated: "alienated returning"
    and effect: "\<forall>p. christForm p \<longrightarrow> valid p"
    and oneBaptism: "\<forall>p. valid p \<longrightarrow> \<not> baptizeAgain p"
    and returnRule: "\<forall>p. alienated p \<longrightarrow> reconcile p"
  shows "valid returning \<and> reconcile returning \<and> \<not> baptizeAgain returning"
  using assms by metis

lemma exceptional_prenatal_sanctification_does_not_establish_prenatal_baptism:
  fixes prophet :: "'person"
    and born baptized sanctified :: "'person \<Rightarrow> bool"
  assumes unborn: "\<not> born prophet"
    and grace: "sanctified prophet"
    and priorBirth: "\<forall>p. baptized p \<longrightarrow> born p"
  shows "sanctified prophet \<and> \<not> baptized prophet"
  using assms by metis

lemma a_sponsors_mistaken_motive_does_not_imply_absence_of_the_ministers_intention:
  fixes infantRite :: "'case"
    and wrongMotive ministerIntends preserved baptizes :: "'case \<Rightarrow> bool"
  assumes sponsor: "wrongMotive infantRite"
    and intention: "ministerIntends infantRite"
    and rite: "preserved infantRite"
    and sufficiency: "\<forall>x. ministerIntends x \<longrightarrow> preserved x \<longrightarrow> baptizes x"
  shows "baptizes infantRite \<and> \<not> (\<forall>x. wrongMotive x \<longrightarrow> \<not> ministerIntends x)"
  using assms by metis

lemma a_profession_for_an_infant_can_be_true_in_a_sacramental_sense_without_a_present_act_of_belief:
  fixes child :: "'person"
    and signOfFaith calledFaithful actualBelief :: "'person \<Rightarrow> bool"
  assumes reception: "signOfFaith child"
    and immaturity: "\<not> actualBelief child"
    and sacramentalName: "\<forall>p. signOfFaith p \<longrightarrow> calledFaithful p"
  shows "calledFaithful child \<and> \<not> (\<forall>p. calledFaithful p \<longrightarrow> actualBelief p)"
  using the_sacramental_name_faithful_does_not_entail_the_infants_present_act_of_believing[where infant=child and baptized=signOfFaith and calledFaithful=calledFaithful and assents=actualBelief, OF reception sacramentalName immaturity] .

lemma an_exceptional_permission_to_anoint_does_not_establish_an_ordinary_presbyteral_office:
  fixes exceptional ordinaryCase :: "'case"
    and allowed bishopAvailable :: "'case \<Rightarrow> bool"
  assumes localConcession: "allowed exceptional"
    and ordinarySetting: "bishopAvailable ordinaryCase"
    and officeRule: "\<forall>x. bishopAvailable x \<longrightarrow> \<not> allowed x"
  shows "allowed exceptional \<and> \<not> (\<forall>x. allowed x)"
  using assms by metis

lemma superiority_for_strengthening_is_compatible_with_baptisms_priority_for_remission:
  fixes baptism confirmation :: "'rite"
    and strength remission :: "'rite \<Rightarrow> nat"
  assumes growth: "strength baptism < strength confirmation"
    and forgiveness: "remission confirmation < remission baptism"
  shows "\<not> (\<forall>x y. strength x < strength y \<longrightarrow> remission x < remission y)"
  using assms by (metis less_asym)

lemma an_ignorant_grammatical_error_does_not_itself_require_rebaptism:
  fixes caseInLetter :: "'washing"
    and linguisticallyDefective intendsChurch requiresRepeat :: "'washing \<Rightarrow> bool"
  assumes pronunciation: "linguisticallyDefective caseInLetter"
    and intention: "intendsChurch caseInLetter"
    and noRepetition: "\<not> requiresRepeat caseInLetter"
  shows "(\<exists>w. linguisticallyDefective w \<and> intendsChurch w) \<and> \<not> (\<forall>w. linguisticallyDefective w \<longrightarrow> requiresRepeat w)"
  using assms by metis

lemma a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism:
  fixes exception :: "'rite"
    and baptismValid prepared :: "'rite \<Rightarrow> bool"
  assumes valid: "baptismValid exception"
    and unprepared: "\<not> prepared exception"
  shows "\<not> (\<forall>r. baptismValid r \<longrightarrow> prepared r)"
  using assms by metis

lemma the_nonrepetition_rule_extends_to_confirmation_under_the_same_consecratory_ground:
  fixes baptism ordination confirmation :: "'rite"
    and consecratesOnce mayRepeat :: "'rite \<Rightarrow> bool"
  assumes washing: "consecratesOnce baptism"
    and office: "consecratesOnce ordination"
    and anointing: "consecratesOnce confirmation"
    and rule: "\<forall>r. consecratesOnce r \<longrightarrow> \<not> mayRepeat r"
  shows "\<not> mayRepeat baptism \<and> \<not> mayRepeat ordination \<and> \<not> mayRepeat confirmation"
  using assms by metis

definition serves_in_creation :: "('ord \<Rightarrow> 'agent) \<Rightarrow>
    ('ord \<Rightarrow> 'agent \<Rightarrow> 'agent \<Rightarrow> bool) \<Rightarrow> 'ord \<Rightarrow> 'agent \<Rightarrow> bool" where
  "serves_in_creation author worksThrough w minister \<longleftrightarrow>
     worksThrough w (author w) minister \<and> minister \<noteq> author w"

lemma lombards_possible_creation_through_a_minister_preserves_the_divine_author:
  fixes god servant :: "'agent" and author :: "'ord \<Rightarrow> 'agent"
    and worksThrough :: "'ord \<Rightarrow> 'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes distinct: "servant \<noteq> god"
    and authorship: "\<forall>w a m. worksThrough w a m \<longrightarrow> author w = a"
    and possible: "\<exists>w. worksThrough w god servant"
  shows "\<exists>w. author w = god \<and> serves_in_creation author worksThrough w servant \<and>
    \<not> (\<forall>a. serves_in_creation author worksThrough w a \<longrightarrow> a = author w)"
proof -
  obtain w where grant: "worksThrough w god servant" using possible by blast
  have source: "author w = god" using authorship grant by blast
  have role: "serves_in_creation author worksThrough w servant"
    using grant distinct source by (simp add: serves_in_creation_def)
  show ?thesis using source role distinct by metis
qed

lemma possible_creation_through_a_minister_does_not_entail_an_actual_grant:
  fixes god servant :: "'agent"
  assumes distinct: "servant \<noteq> god"
  shows "\<exists>(author :: bool \<Rightarrow> 'agent) (worksThrough :: bool \<Rightarrow> 'agent \<Rightarrow> 'agent \<Rightarrow> bool).
    (\<forall>w. author w = god) \<and> serves_in_creation author worksThrough True servant \<and>
    \<not> serves_in_creation author worksThrough False servant"
  by (rule exI[where x="\<lambda>_. god"], rule exI[where x="\<lambda>w a m. w = True \<and> a = god \<and> m = servant"])
     (simp add: distinct serves_in_creation_def)

lemma fruit_in_the_watered_garden_does_not_require_fruit_in_the_channel:
  fixes channel garden :: "'place"
    and gift :: "'water"
    and conducts irrigates :: "'place \<Rightarrow> 'water \<Rightarrow> bool"
    and pure :: "'water \<Rightarrow> bool"
    and fruitful :: "'place \<Rightarrow> bool"
  assumes conduit: "conducts channel gift"
    and delivery: "\<forall>x. conducts channel x \<longrightarrow> irrigates garden x"
    and purity: "pure gift"
    and growth: "\<forall>x. irrigates garden x \<longrightarrow> pure x \<longrightarrow> fruitful garden"
    and barren: "\<not> fruitful channel"
  shows "fruitful garden \<and> channel \<noteq> garden \<and> \<not> (\<forall>p. conducts p gift \<longrightarrow> fruitful p)"
  using assms by metis

lemma the_visible_sanctification_attributed_to_moses_yields_no_spiritual_fruit_without_the_inward_gift:
  fixes god moses :: "'agent"
    and rite :: "'rite"
    and outward inward :: "'agent \<Rightarrow> 'rite \<Rightarrow> bool"
    and fruit :: "'rite \<Rightarrow> bool"
  assumes minister: "outward moses rite"
    and benefit: "\<forall>r. fruit r \<longrightarrow> inward god r"
    and noInward: "\<not> inward god rite"
  shows "outward moses rite \<and> \<not> fruit rite \<and> \<not> (\<forall>r. outward moses r \<longrightarrow> fruit r)"
  using assms by blast

lemma the_sameness_of_absent_testimony_cannot_decide_the_past_fact_of_baptism:
  fixes earlier first :: "'history"
    and inquiry :: "'history \<Rightarrow> 'record"
    and noEvidence :: "'record"
    and priorBaptism administer treatedAsRepeat :: "'history \<Rightarrow> bool"
  assumes former: "priorBaptism earlier"
    and firstRite: "\<not> priorBaptism first"
    and searchEarlier: "inquiry earlier = noEvidence"
    and searchFirst: "inquiry first = noEvidence"
    and care: "\<forall>h. inquiry h = noEvidence \<longrightarrow> administer h"
    and judgmentRule: "\<forall>h. treatedAsRepeat h \<longrightarrow> inquiry h \<noteq> noEvidence"
  shows "(administer earlier \<and> administer first) \<and> (\<not> treatedAsRepeat earlier \<and> \<not> treatedAsRepeat first) \<and> \<not> (\<exists>decidePrior::'record \<Rightarrow> bool. \<forall>h. decidePrior (inquiry h) \<longleftrightarrow> priorBaptism h)"
  using assms by metis

lemma correcting_the_baptismal_judgment_of_cyprian_is_insufficient_to_establish_superior_merit:
  fixes reader cyprian peter :: "'person"
    and baptism gentiles :: "'issue"
    and correct :: "'person \<Rightarrow> 'issue \<Rightarrow> bool"
    and better :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes baptismalJudgment: "correct reader baptism \<and> \<not> correct cyprian baptism"
    and gentileJudgment: "correct reader gentiles \<and> \<not> correct peter gentiles"
    and petrineExample: "\<not> better reader peter"
    and comparison: "better reader cyprian \<longrightarrow> better reader peter"
  shows "\<not> better reader cyprian \<and> \<not> (\<forall>p q issue. correct p issue \<longrightarrow> \<not> correct q issue \<longrightarrow> better p q) \<and> (\<exists>issue. correct reader issue \<and> \<not> correct cyprian issue)"
  using assms by metis

lemma the_ordinary_fast_concerns_both_parties_and_a_failure_of_either_requires_necessity_under_this_rule:
  fixes ministerFasts recipientFasts necessary withinDiscipline :: "'celebration \<Rightarrow> bool"
  assumes discipline: "\<forall>x. withinDiscipline x \<longrightarrow> (necessary x \<or> (ministerFasts x \<and> recipientFasts x))"
  shows "(\<forall>x. withinDiscipline x \<longrightarrow> \<not> necessary x \<longrightarrow> ministerFasts x \<and> recipientFasts x) \<and> (\<forall>x. withinDiscipline x \<longrightarrow> (\<not> ministerFasts x \<or> \<not> recipientFasts x) \<longrightarrow> necessary x)"
  using assms by metis

lemma repeating_one_of_the_three_once_conferred_rites_falls_under_the_injury_maxim:
  fixes baptism orders confirmation :: "'rite"
    and consecratesOnce mayRepeat repeated injured :: "'rite \<Rightarrow> bool"
  assumes wash: "consecratesOnce baptism"
    and office: "consecratesOnce orders"
    and anointing: "consecratesOnce confirmation"
    and once: "\<forall>r. consecratesOnce r \<longrightarrow> \<not> mayRepeat r"
    and injury: "\<forall>r. \<not> mayRepeat r \<longrightarrow> repeated r \<longrightarrow> injured r"
  shows "(\<forall>r. (r = baptism \<or> r = orders \<or> r = confirmation) \<longrightarrow> repeated r \<longrightarrow> injured r) \<and> \<not> mayRepeat confirmation"
proof -
 have three: "\<not> mayRepeat baptism \<and> \<not> mayRepeat orders \<and> \<not> mayRepeat confirmation"
  by (rule the_nonrepetition_rule_extends_to_confirmation_under_the_same_consecratory_ground[where baptism=baptism and ordination=orders and confirmation=confirmation and consecratesOnce=consecratesOnce and mayRepeat=mayRepeat, OF wash office anointing once])
 show ?thesis using three injury by metis
qed

lemma three_distinct_plunges_may_all_belong_to_one_baptism:
  fixes firstPlunge secondPlunge thirdPlunge :: "'plunge"
    and rite :: "'rite"
    and celebration :: "'plunge \<Rightarrow> 'rite"
    and baptism :: "'rite \<Rightarrow> bool"
  assumes different: "firstPlunge \<noteq> secondPlunge \<and> firstPlunge \<noteq> thirdPlunge \<and> secondPlunge \<noteq> thirdPlunge"
    and oneRite: "celebration firstPlunge = rite \<and> celebration secondPlunge = rite \<and> celebration thirdPlunge = rite"
    and given: "baptism rite"
  shows "(\<exists>x y z. x \<noteq> y \<and> x \<noteq> z \<and> y \<noteq> z \<and> celebration x = rite \<and> celebration y = rite \<and> celebration z = rite \<and> baptism rite) \<and> \<not> (\<forall>x y. celebration x = celebration y \<longrightarrow> x = y)"
  using assms by metis

lemma the_permission_to_baptize_when_the_priests_are_absent_and_danger_is_imminent_does_not_establish_an_ordinary_office:
  fixes urgent routine :: "'case"
    and priestsAbsent danger permission permittedWoman holy :: "'case \<Rightarrow> bool"
  assumes circumstances: "priestsAbsent urgent \<and> danger urgent"
    and exception: "\<forall>x. priestsAbsent x \<longrightarrow> danger x \<longrightarrow> permission x"
    and ordinary: "\<not> danger routine"
    and layLimit: "\<forall>x. permission x \<longrightarrow> danger x"
    and womanRule: "\<forall>x. permittedWoman x \<longrightarrow> danger x"
    and holyCase: "holy routine"
  shows "(permission urgent \<and> \<not> permission routine) \<and> (holy routine \<and> \<not> permittedWoman routine) \<and> \<not> (\<forall>x. holy x \<longrightarrow> permittedWoman x)"
  using assms by metis

lemma the_ministerial_and_calendar_exceptions_jointly_permit_an_emergency_baptism_outside_the_two_customary_vigils:
  fixes urgent routine :: "'case"
    and day easter pentecost :: "'day"
    and ministersAbsent danger allowedMinister permittedWoman holy :: "'case \<Rightarrow> bool"
    and baptizeOn :: "'case \<Rightarrow> 'day \<Rightarrow> bool"
  assumes circumstances: "ministersAbsent urgent \<and> danger urgent"
    and exception: "\<forall>x. ministersAbsent x \<longrightarrow> danger x \<longrightarrow> allowedMinister x"
    and ordinary: "\<not> danger routine"
    and layLimit: "\<forall>x. allowedMinister x \<longrightarrow> danger x"
    and womanRule: "\<forall>x. permittedWoman x \<longrightarrow> danger x"
    and holyCase: "holy routine"
    and outside: "day \<noteq> easter \<and> day \<noteq> pentecost"
    and urgency: "\<forall>x. danger x \<longrightarrow> (\<forall>t. baptizeOn x t)"
  shows "(allowedMinister urgent \<and> baptizeOn urgent day) \<and> (\<exists>x t. baptizeOn x t \<and> t \<noteq> easter \<and> t \<noteq> pentecost) \<and> (holy routine \<and> \<not> permittedWoman routine)"
proof -
 have ministry: "(allowedMinister urgent \<and> \<not> allowedMinister routine) \<and> (holy routine \<and> \<not> permittedWoman routine) \<and> \<not> (\<forall>x. holy x \<longrightarrow> permittedWoman x)"
  by (rule the_permission_to_baptize_when_the_priests_are_absent_and_danger_is_imminent_does_not_establish_an_ordinary_office[where urgent=urgent and routine=routine and priestsAbsent=ministersAbsent and danger=danger and permission=allowedMinister and permittedWoman=permittedWoman and holy=holy, OF circumstances exception ordinary layLimit womanRule holyCase])
 show ?thesis using ministry circumstances outside urgency by blast
qed

lemma augustines_suspension_of_judgment_about_an_entirely_playful_act_is_distinct_from_the_schools_negative_determination:
  fixes theatrical :: "'act"
    and immerses formula intendsBaptism approvedBySchool affirmedByAugustine deniedByAugustine :: "'act \<Rightarrow> bool"
  assumes water: "immerses theatrical"
    and words: "formula theatrical"
    and onlyPlay: "\<not> intendsBaptism theatrical"
    and requirement: "\<forall>x. approvedBySchool x \<longrightarrow> intendsBaptism x"
    and reservation: "\<not> affirmedByAugustine theatrical \<and> \<not> deniedByAugustine theatrical"
  shows "(\<not> affirmedByAugustine theatrical \<and> \<not> deniedByAugustine theatrical) \<and> \<not> approvedBySchool theatrical \<and> \<not> (\<forall>x. immerses x \<longrightarrow> formula x \<longrightarrow> approvedBySchool x)"
proof -
 have features: "\<not> (\<forall>x. immerses x \<longrightarrow> formula x \<longrightarrow> approvedBySchool x)"
  by (rule a_simulated_washing_can_satisfy_outward_features[where play=theatrical and immerses=immerses and formula=formula and intendsBaptism=intendsBaptism and baptism=approvedBySchool, OF water words onlyPlay requirement])
 show ?thesis using features reservation onlyPlay requirement by blast
qed

lemma the_baptismal_pledge_binds_the_grown_child_and_leaves_the_diligent_sponsor_with_a_different_duty:
  fixes child sponsor :: "'person"
    and answersFor mustCare diligent owesPledge breaches answerableForBreach :: "'person \<Rightarrow> bool"
  assumes sponsorship: "answersFor sponsor"
    and duty: "\<forall>p. answersFor p \<longrightarrow> mustCare p"
    and effort: "diligent sponsor"
    and limit: "\<forall>p. answersFor p \<longrightarrow> diligent p \<longrightarrow> \<not> answerableForBreach p"
    and maturity: "owesPledge child"
    and failure: "breaches child"
    and responsibility: "\<forall>p. owesPledge p \<longrightarrow> breaches p \<longrightarrow> answerableForBreach p"
  shows "(mustCare sponsor \<and> \<not> answerableForBreach sponsor) \<and> answerableForBreach child \<and> sponsor \<noteq> child \<and> \<not> (\<forall>p. mustCare p \<longrightarrow> answerableForBreach p)"
  using assms by metis

lemma the_leap_in_elizabeths_womb_does_not_determine_whether_the_unborn_child_already_exercised_faith:
  fixes child mother :: "'person"
    and leap :: "'sign"
    and occurs :: "'sign \<Rightarrow> bool"
    and grasps :: "'person \<Rightarrow> 'sign \<Rightarrow> bool"
    and believesMessage inwardlyJustified :: "'person \<Rightarrow> bool"
  assumes movement: "occurs leap"
    and olderReader: "grasps mother leap"
    and alternative: "\<not> grasps child leap"
    and actRequiresGrasp: "\<forall>p. believesMessage p \<longrightarrow> grasps p leap"
    and grace: "inwardlyJustified child"
  shows "(occurs leap \<and> grasps mother leap \<and> \<not> believesMessage child) \<and> mother \<noteq> child \<and> inwardlyJustified child \<and> \<not> (\<forall>p. inwardlyJustified p \<longrightarrow> believesMessage p)"
  using assms by metis

lemma the_ordering_of_instruction_before_adjuration_and_both_before_baptism_distinguishes_their_tasks:
  fixes instruction adjuration washing :: "'rite"
    and occurs :: "'rite \<Rightarrow> nat"
    and teaches addressesAdversary :: "'rite \<Rightarrow> bool"
  assumes orderOne: "occurs instruction < occurs adjuration"
    and orderTwo: "occurs adjuration < occurs washing"
    and first: "teaches instruction"
    and second: "addressesAdversary adjuration"
  shows "(occurs instruction < occurs washing \<and> instruction \<noteq> adjuration \<and> adjuration \<noteq> washing) \<and> (teaches instruction \<and> addressesAdversary adjuration)"
  using assms by (metis less_irrefl less_trans)

lemma the_creed_can_collect_the_articles_of_faith_and_also_mark_the_profession_by_which_a_believer_is_recognized:
  fixes believer other :: "'person"
    and creed :: "'formula"
    and required :: "'article \<Rightarrow> bool"
    and contains :: "'formula \<Rightarrow> 'article \<Rightarrow> bool"
    and professes recognized :: "'person \<Rightarrow> 'formula \<Rightarrow> bool"
  assumes collection: "\<forall>p. required p \<longrightarrow> contains creed p"
    and first: "professes believer creed"
    and second: "\<not> professes other creed"
    and sign: "\<forall>x. recognized x creed \<longleftrightarrow> professes x creed"
  shows "(\<forall>p. required p \<longrightarrow> contains creed p) \<and> (recognized believer creed \<and> \<not> recognized other creed) \<and> \<not> (\<forall>x. recognized x creed)"
  using assms by blast

lemma prebaptismal_instruction_can_make_the_professed_obligation_known_without_being_a_condition_of_every_valid_baptism:
  fixes ordinary exception :: "'case"
    and instructed understandsObligation valid :: "'case \<Rightarrow> bool"
  assumes teaching: "instructed ordinary"
    and effect: "\<forall>c. instructed c \<longrightarrow> understandsObligation c"
    and validCase: "valid exception"
    and unprepared: "\<not> instructed exception"
  shows "(instructed ordinary \<and> understandsObligation ordinary) \<and> (valid exception \<and> \<not> instructed exception) \<and> \<not> (\<forall>c. valid c \<longrightarrow> instructed c)"
proof -
 have limit: "\<not> (\<forall>c. valid c \<longrightarrow> instructed c)"
  by (rule a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism[where exception=exception and baptismValid=valid and prepared=instructed, OF validCase unprepared])
 show ?thesis using teaching effect validCase unprepared limit by blast
qed

lemma the_child_benefiting_from_exorcism_is_distinct_from_the_adversarial_power_against_which_it_is_directed:
  fixes child adversary :: "'being"
    and rite :: "'rite"
    and benefits targets :: "'rite \<Rightarrow> 'being \<Rightarrow> bool"
    and createdGood :: "'being \<Rightarrow> bool"
  assumes creation: "createdGood child"
    and recipient: "benefits rite child"
    and enemy: "targets rite adversary"
    and distinction: "\<not> targets rite child"
  shows "(createdGood child \<and> benefits rite child \<and> \<not> targets rite child) \<and> (targets rite adversary \<and> child \<noteq> adversary) \<and> \<not> (\<forall>x. benefits rite x \<longrightarrow> targets rite x)"
  using assms by blast

lemma addressing_an_infant_as_faithful_and_rejecting_the_adversary_do_not_impute_either_a_personal_profession_or_an_evil_created_nature:
  fixes child adversary :: "'person"
    and signOfFaith calledFaithful actualBelief benefited targeted :: "'person \<Rightarrow> bool"
  assumes reception: "signOfFaith child"
    and sacramentalName: "\<forall>p. signOfFaith p \<longrightarrow> calledFaithful p"
    and immaturity: "\<not> actualBelief child"
    and recipient: "benefited child"
    and object: "targeted adversary"
    and created: "\<not> targeted child"
  shows "(calledFaithful child \<and> \<not> actualBelief child) \<and> (benefited child \<and> \<not> targeted child) \<and> child \<noteq> adversary"
proof -
 have name: "calledFaithful child \<and> \<not> actualBelief child"
  using a_profession_for_an_infant_can_be_true_in_a_sacramental_sense_without_a_present_act_of_belief[where child=child and signOfFaith=signOfFaith and calledFaithful=calledFaithful and actualBelief=actualBelief, OF reception immaturity sacramentalName] immaturity by blast
 show ?thesis using name recipient object created by blast
qed

lemma the_distinction_between_faith_and_baptismal_intention_preserves_the_validity_of_an_erring_ministers_solemn_act:
  fixes empty sincere :: "'act"
    and fullExterior mistaken intendsBaptism valid mayRepeat :: "'act \<Rightarrow> bool"
  assumes forms: "fullExterior empty \<and> fullExterior sincere"
    and error: "mistaken empty \<and> mistaken sincere"
    and intentions: "\<not> intendsBaptism empty \<and> intendsBaptism sincere"
    and necessary: "\<forall>x. valid x \<longrightarrow> intendsBaptism x"
    and sufficient: "\<forall>x. fullExterior x \<longrightarrow> intendsBaptism x \<longrightarrow> valid x"
    and once: "\<forall>x. valid x \<longrightarrow> \<not> mayRepeat x"
  shows "(mistaken sincere \<and> valid sincere \<and> \<not> mayRepeat sincere) \<and> (fullExterior empty \<and> \<not> valid empty) \<and> \<not> (\<forall>x. mistaken x \<longrightarrow> mayRepeat x)"
proof -
 note cases = ambroses_warning_about_three_names_is_restricted_by_lombard_to_absence_of_baptismal_intention[where empty=empty and sincere=sincere and fullExterior=fullExterior and mistaken=mistaken and intendsBaptism=intendsBaptism and valid=valid, OF forms error intentions necessary sufficient]
 show ?thesis using cases once forms error by blast
qed

lemma the_rubric_identifies_the_spoken_form_without_deciding_between_two_wordings_of_the_same_signification:
  fixes salvation sanctification :: "'words"
    and formSense :: "'sense"
    and means :: "'words \<Rightarrow> 'sense"
    and substantiallyFits :: "'words \<Rightarrow> bool"
  assumes different: "salvation \<noteq> sanctification"
    and first: "means salvation = formSense"
    and second: "means sanctification = formSense"
    and criterion: "\<forall>words. substantiallyFits words \<longleftrightarrow> means words = formSense"
  shows "(substantiallyFits salvation \<and> substantiallyFits sanctification) \<and> \<not> (\<exists>only. \<forall>words. substantiallyFits words \<longrightarrow> words = only)"
  using assms by metis

lemma the_recipient_still_to_be_baptized_and_the_recipient_already_baptized_are_different_conditions_in_the_two_texts_of_gregory:
  fixes candidate baptizedCase :: "'occasion"
    and lacksBishop awaits already :: "'occasion \<Rightarrow> bool"
    and gregorianRecipient scholasticRecipient :: "'occasion \<Rightarrow> bool"
  assumes candidateFacts: "lacksBishop candidate \<and> awaits candidate"
    and baptizedFacts: "lacksBishop baptizedCase \<and> already baptizedCase"
    and stages: "\<forall>t. awaits t \<longrightarrow> \<not> already t"
    and epistle: "\<forall>t. gregorianRecipient t \<longleftrightarrow> (lacksBishop t \<and> awaits t)"
    and quotation: "\<forall>t. scholasticRecipient t \<longleftrightarrow> (lacksBishop t \<and> already t)"
  shows "(gregorianRecipient candidate \<and> \<not> scholasticRecipient candidate) \<and> (scholasticRecipient baptizedCase \<and> \<not> gregorianRecipient baptizedCase)"
  using assms by metis

lemma one_concession_for_the_distress_can_extend_to_several_occasions_without_creating_an_ordinary_presbyteral_office:
  fixes first second ordinaryCase :: "'case"
    and letter :: "'grant"
    and distress lacksBishop allowed bishopAvailable :: "'case \<Rightarrow> bool"
    and covers :: "'grant \<Rightarrow> 'case \<Rightarrow> bool"
  assumes distinct: "first \<noteq> second"
    and firstNeed: "distress first \<and> lacksBishop first"
    and secondNeed: "distress second \<and> lacksBishop second"
    and scope: "\<forall>x. distress x \<longrightarrow> lacksBishop x \<longrightarrow> covers letter x"
    and authorization: "\<forall>x. covers letter x \<longrightarrow> allowed x"
    and ordinarySetting: "bishopAvailable ordinaryCase"
    and officeRule: "\<forall>x. bishopAvailable x \<longrightarrow> \<not> allowed x"
  shows "(covers letter first \<and> covers letter second \<and> allowed first \<and> allowed second) \<and> \<not> (\<forall>x. allowed x) \<and> \<not> (\<forall>x y. covers letter x \<longrightarrow> covers letter y \<longrightarrow> x = y)"
proof -
 have one: "covers letter first" using scope firstNeed by blast
 have two: "covers letter second" using scope secondNeed by blast
 have granted: "allowed first" by (rule authorization[rule_format, OF one])
 note limited = an_exceptional_permission_to_anoint_does_not_establish_an_ordinary_presbyteral_office[where exceptional=first and ordinaryCase=ordinaryCase and allowed=allowed and bishopAvailable=bishopAvailable, OF granted ordinarySetting officeRule]
 show ?thesis using one two authorization distinct limited by blast
qed

lemma the_preparatory_purpose_in_the_rabanus_clause_can_be_real_without_an_exorcism_itself_administering_baptism:
  fixes child enemy :: "'being"
    and adjuration baptism :: "'rite"
    and benefits targets :: "'rite \<Rightarrow> 'being \<Rightarrow> bool"
    and good :: "'being \<Rightarrow> bool"
    and aimsToRemove :: "'rite \<Rightarrow> 'being \<Rightarrow> bool"
    and impedes :: "'being \<Rightarrow> 'rite \<Rightarrow> bool"
    and administers :: "'rite \<Rightarrow> 'rite \<Rightarrow> bool"
  assumes created: "good child"
    and recipient: "benefits adjuration child"
    and address: "targets adjuration enemy"
    and innocentNature: "\<not> targets adjuration child"
    and obstacle: "impedes enemy baptism"
    and purpose: "\<forall>r x. targets r x \<longrightarrow> impedes x baptism \<longrightarrow> aimsToRemove r x"
    and preparation: "\<not> administers adjuration baptism"
  shows "(child \<noteq> enemy \<and> benefits adjuration child \<and> aimsToRemove adjuration enemy) \<and> \<not> administers adjuration baptism \<and> \<not> (\<forall>r x. aimsToRemove r x \<longrightarrow> impedes x baptism \<longrightarrow> administers r baptism)"
proof -
 note roles = the_child_benefiting_from_exorcism_is_distinct_from_the_adversarial_power_against_which_it_is_directed[where child=child and adversary=enemy and rite=adjuration and benefits=benefits and targets=targets and createdGood=good, OF created recipient address innocentNature]
 show ?thesis using roles obstacle purpose preparation by blast
qed

lemma the_order_of_clay_and_washing_in_john_can_figure_instruction_before_baptism_without_making_clay_a_baptismal_requirement:
  fixes ordinary exceptional :: "'case"
    and clay siloam :: "'sign"
    and narratedAt :: "'sign \<Rightarrow> nat"
    and instructed understands valid usesClay :: "'case \<Rightarrow> bool"
  assumes sequence: "narratedAt clay < narratedAt siloam"
    and teaching: "instructed ordinary"
    and purpose: "\<forall>x. instructed x \<longrightarrow> understands x"
    and validity: "valid exceptional"
    and unprepared: "\<not> instructed exceptional"
    and matter: "\<not> usesClay exceptional"
  shows "(clay \<noteq> siloam \<and> understands ordinary) \<and> (valid exceptional \<and> \<not> instructed exceptional \<and> \<not> usesClay exceptional) \<and> \<not> (\<forall>x. valid x \<longrightarrow> usesClay x)"
proof -
 note cases = prebaptismal_instruction_can_make_the_professed_obligation_known_without_being_a_condition_of_every_valid_baptism[where ordinary=ordinary and exception=exceptional and instructed=instructed and understandsObligation=understands and valid=valid, OF teaching purpose validity unprepared]
 have different: "clay \<noteq> siloam" using sequence by auto
 show ?thesis using cases different matter by blast
qed

lemma the_act_of_a_sponsor_and_the_hearing_of_an_adult_are_distinct_grounds_for_the_application_of_baptismal_language:
  fixes child adult sponsor :: "'person"
    and signOfFaith calledFaithful personalBelief hears :: "'person \<Rightarrow> bool"
    and speaksFor :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes reception: "signOfFaith child"
    and immature: "\<not> personalBelief child"
    and nameRule: "\<forall>p. signOfFaith p \<longrightarrow> calledFaithful p"
    and adultCase: "hears adult \<and> personalBelief adult"
    and sponsee: "speaksFor sponsor child"
    and adultAct: "speaksFor adult adult"
    and noChildSpeech: "\<not> speaksFor child child"
  shows "(calledFaithful child \<and> \<not> personalBelief child \<and> speaksFor sponsor child) \<and> (hears adult \<and> speaksFor adult adult) \<and> (child \<noteq> adult \<and> child \<noteq> sponsor) \<and> \<not> (\<forall>p. calledFaithful p \<longrightarrow> speaksFor p p)"
proof -
 note infantCase = a_profession_for_an_infant_can_be_true_in_a_sacramental_sense_without_a_present_act_of_belief[where child=child and signOfFaith=signOfFaith and calledFaithful=calledFaithful and actualBelief=personalBelief, OF reception immature nameRule]
 show ?thesis using infantCase immature adultCase sponsee adultAct noChildSpeech by metis
qed

lemma an_error_about_the_dead_among_the_baptized_corinthians_can_be_corrected_by_the_truth_they_already_confess_about_christ:
  fixes hearer christ :: "'person"
    and general :: "'claim"
    and died rises baptized :: "'person \<Rightarrow> bool"
    and holdsJudgment :: "'person \<Rightarrow> 'claim \<Rightarrow> bool"
    and correct :: "'claim \<Rightarrow> bool"
  assumes rite: "baptized hearer"
    and denial: "holdsJudgment hearer general"
    and claimMeaning: "correct general \<longleftrightarrow> (\<forall>x. died x \<longrightarrow> \<not> rises x)"
    and passion: "died christ"
    and resurrection: "rises christ"
  shows "(baptized hearer \<and> holdsJudgment hearer general \<and> \<not> correct general) \<and> (\<exists>x. died x \<and> rises x) \<and> \<not> (\<forall>p j. baptized p \<longrightarrow> holdsJudgment p j \<longrightarrow> correct j)"
  using assms by metis

lemma a_mistaken_reading_does_not_make_a_true_gospel_false_or_require_the_correction_of_the_baptism_belonging_to_christ:
  fixes gospel baptism misreading :: "'object"
    and genuine correctable retain :: "'object \<Rightarrow> bool"
  assumes gospelTrue: "genuine gospel"
    and rite: "genuine baptism"
    and mistake: "correctable misreading"
    and preserve: "\<forall>x. genuine x \<longrightarrow> retain x"
    and repair: "\<forall>x. correctable x \<longrightarrow> \<not> retain x"
  shows "(retain gospel \<and> retain baptism) \<and> (misreading \<noteq> gospel \<and> misreading \<noteq> baptism) \<and> \<not> (\<forall>x. correctable misreading \<longrightarrow> \<not> retain x)"
  using assms by metis

lemma return_from_schism_preserves_the_original_baptism_while_removing_the_obstacle_to_its_saving_fruit:
  fixes separation returnToCommunion :: "'stage"
    and baptism :: "'rite"
    and held :: "'stage \<Rightarrow> 'rite \<Rightarrow> bool"
    and alienated reconciled repeated :: "'stage \<Rightarrow> bool"
    and saves :: "'stage \<Rightarrow> 'rite \<Rightarrow> bool"
  assumes original: "held separation baptism"
    and retained: "held returnToCommunion baptism"
    and outside: "alienated separation"
    and barrier: "\<forall>t. alienated t \<longrightarrow> \<not> saves t baptism"
    and returning: "reconciled returnToCommunion"
    and restored: "\<forall>t. held t baptism \<longrightarrow> reconciled t \<longrightarrow> saves t baptism"
    and oneRite: "\<forall>t. held t baptism \<longrightarrow> \<not> repeated t"
  shows "(held separation baptism \<and> \<not> saves separation baptism) \<and> (saves returnToCommunion baptism \<and> \<not> repeated returnToCommunion) \<and> separation \<noteq> returnToCommunion \<and> \<not> (\<forall>t. held t baptism \<longrightarrow> saves t baptism)"
proof -
 note course = when_sincerity_removes_the_impediment_the_same_baptism_can_bear_its_fruit_without_repetition[where reception=separation and conversion=returnToCommunion and firstRite=baptism and held=held and feigns=alienated and sincere=reconciled and bearsFruit=saves and repeated=repeated, OF original retained outside barrier returning restored oneRite]
 show ?thesis using course by blast
qed

lemma the_ecclesial_condition_for_the_saving_benefit_of_almsgiving_and_baptism_does_not_make_every_baptized_members_life_good:
  fixes separated unrepentant :: "'person"
    and inChurch baptized givesAlms livesWell attainsLife profitFromAlms :: "'person \<Rightarrow> bool"
  assumes outside: "\<not> inChurch separated"
    and generous: "givesAlms separated"
    and ecclesial: "\<forall>p. profitFromAlms p \<longrightarrow> inChurch p"
    and member: "inChurch unrepentant"
    and rite: "baptized unrepentant"
    and badLife: "\<not> livesWell unrepentant"
    and condition: "\<forall>p. inChurch p \<longrightarrow> baptized p \<longrightarrow> attainsLife p \<longrightarrow> livesWell p"
  shows "(givesAlms separated \<and> \<not> profitFromAlms separated) \<and> (inChurch unrepentant \<and> baptized unrepentant \<and> \<not> attainsLife unrepentant) \<and> \<not> (\<forall>p. inChurch p \<longrightarrow> baptized p \<longrightarrow> attainsLife p)"
  using assms by metis

lemma johns_prior_recognition_of_the_lord_and_his_later_learning_of_the_reservation_of_power_concern_two_distinct_truths:
  fixes identity reservation :: "'truth"
    and before after :: "'stage"
    and known :: "'stage \<Rightarrow> 'truth \<Rightarrow> bool"
    and recognition :: "bool"
  assumes protest: "recognition"
    and witness: "recognition \<longrightarrow> known before identity"
    and unknown: "\<not> known before reservation"
    and dove: "known after reservation"
  shows "(known before identity \<and> \<not> known before reservation \<and> known after reservation) \<and> (identity \<noteq> reservation \<and> before \<noteq> after) \<and> \<not> (\<forall>q. known after q \<longrightarrow> known before q)"
  using assms by metis

lemma naming_each_baptism_after_its_proprietor_would_multiply_the_names_of_peter_and_paul_under_the_hypothesis_of_delegation:
  fixes peter paul christ :: "'agent"
    and first second :: "'rite"
    and minister actualOwner grantedOwner :: "'rite \<Rightarrow> 'agent"
    and nameOf :: "'agent \<Rightarrow> 'name"
    and quality :: "'agent \<Rightarrow> nat"
  assumes distinct: "peter \<noteq> paul"
    and ministry: "minister first = peter \<and> minister second = paul"
    and actual: "actualOwner first = christ \<and> actualOwner second = christ"
    and transfer: "\<forall>r. grantedOwner r = minister r"
    and designation: "\<forall>x y. nameOf x = nameOf y \<longrightarrow> x = y"
    and equalForce: "quality peter = quality christ \<and> quality paul = quality christ"
  shows "(nameOf (actualOwner first) = nameOf (actualOwner second) \<and> minister first \<noteq> minister second) \<and> (nameOf (grantedOwner first) \<noteq> nameOf (grantedOwner second) \<and> quality (grantedOwner first) = quality (grantedOwner second))"
proof -
 have agents: "minister first \<noteq> minister second" using ministry distinct by auto
 have one: "actualOwner first = christ" and two: "actualOwner second = christ" using actual by blast+
 have rule: "\<forall>r. nameOf (actualOwner r) = nameOf (actualOwner r)" by simp
 note current = one_principal_gives_equal_sacramental_quality_through_unequal_ministers[where firstAct=first and secondAct=second and christ=christ and principal=actualOwner and minister=minister and sacramental="\<lambda>r. nameOf (actualOwner r)" and sourceQuality=nameOf, OF one two agents rule]
 have grantPeter: "grantedOwner first = peter" and grantPaul: "grantedOwner second = paul" using transfer ministry by auto
 show ?thesis using current grantPeter grantPaul equalForce distinct designation by metis
qed

lemma unequal_excellence_in_preaching_and_prudence_is_compatible_with_equal_baptism_through_the_same_principal:
  fixes first second :: "'act"
    and peter paul christ :: "'agent"
    and minister principal :: "'act \<Rightarrow> 'agent"
    and strength quality :: "'agent \<Rightarrow> nat"
    and baptized :: "'act \<Rightarrow> nat"
  assumes ministries: "minister first = peter \<and> minister second = paul"
    and unequal: "strength peter < strength paul"
    and common: "principal first = christ \<and> principal second = christ"
    and derived: "\<forall>r. baptized r = quality (principal r)"
  shows "(strength (minister first) < strength (minister second) \<and> baptized first = baptized second) \<and> \<not> (\<forall>x y. strength (minister x) < strength (minister y) \<longrightarrow> baptized x < baptized y)"
proof -
 have difference: "strength (minister first) < strength (minister second)" using ministries unequal by auto
 have persons: "minister first \<noteq> minister second" using difference by auto
 have one: "principal first = christ" and two: "principal second = christ" using common by blast+
 note same = one_principal_gives_equal_sacramental_quality_through_unequal_ministers[where firstAct=first and secondAct=second and christ=christ and principal=principal and minister=minister and sacramental=baptized and sourceQuality=quality, OF one two persons derived]
 have equal: "baptized first = baptized second" using same by blast
 have noRank: "\<not> baptized first < baptized second" using equal by simp
 show ?thesis using difference equal noRank by blast
qed

lemma johns_excellent_person_and_judass_unworthy_ministry_do_not_determine_the_different_status_of_the_washings_they_give:
  fixes john judas :: "'person"
    and johns christs :: "'rite"
    and rite :: "'person \<Rightarrow> 'rite"
    and merit :: "'person \<Rightarrow> nat"
    and stillNeedsChristianBaptism :: "'rite \<Rightarrow> bool"
  assumes ministrations: "rite john = johns \<and> rite judas = christs"
    and standing: "merit judas < merit john"
    and preparatory: "stillNeedsChristianBaptism johns"
    and received: "\<not> stillNeedsChristianBaptism christs"
  shows "(merit judas < merit john \<and> stillNeedsChristianBaptism (rite john) \<and> \<not> stillNeedsChristianBaptism (rite judas)) \<and> (rite john \<noteq> rite judas \<and> \<not> (\<forall>p q. merit p < merit q \<longrightarrow> stillNeedsChristianBaptism (rite q) \<longrightarrow> stillNeedsChristianBaptism (rite p)))"
  using assms by metis

end
