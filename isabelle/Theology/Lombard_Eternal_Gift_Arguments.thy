theory Lombard_Eternal_Gift_Arguments
  imports Lombard_Indwelling_Charity_Arguments
begin

lemma a_shared_personal_gift_need_not_make_individual_allotments_equal:
  fixes first second :: "'recipient"
    and common :: "'gift"
    and personalGift allotment :: "'recipient \<Rightarrow> 'gift"
  assumes firstGift: "personalGift first = common"
    and secondGift: "personalGift second = common"
    and different: "allotment first \<noteq> allotment second"
  shows "\<exists>a b. personalGift a = personalGift b \<and> allotment a \<noteq> allotment b"
  using assms by metis

lemma being_bestowable_does_not_distinguish_the_personal_modes_of_origin:
  fixes son spirit :: "'person"
    and bestowable begotten :: "'person \<Rightarrow> bool"
  assumes sonGift: "bestowable son \<and> begotten son"
    and spiritGift: "bestowable spirit \<and> \<not> begotten spirit"
  shows "(\<exists>p. bestowable p \<and> begotten p) \<and> (\<exists>p. bestowable p \<and> \<not> begotten p)"
  using assms by metis

lemma common_divinity_does_not_give_every_bearer_the_name_son:
  fixes father :: "'person"
    and hasDivinity isSon :: "'person \<Rightarrow> bool"
  assumes nature: "hasDivinity father"
    and fatherhood: "\<not> isSon father"
  shows "\<not> (\<forall>p. hasDivinity p \<longrightarrow> isSon p)"
  using assms by metis

lemma the_deferred_argument_from_self_giving_yields_a_self_relation:
  fixes spirit :: "'person"
    and gives relatedToGiver :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes selfGift: "gives spirit spirit"
    and rule: "\<forall>giver gift. gives giver gift \<longrightarrow> relatedToGiver gift giver"
  shows "relatedToGiver spirit spirit"
  using assms by metis

lemma the_deferred_self_relation_argument_can_recover_its_self_gift_premise_from_common_operation:
  fixes father son spirit :: "'person"
    and giving :: "'work"
    and performs :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and givenByWork :: "'work \<Rightarrow> 'person"
    and relatedToGiver :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sharedAct: "performs father giving \<and> performs son giving"
    and common: "\<forall>w. performs father w \<longrightarrow> performs son w \<longrightarrow> performs spirit w"
    and recipient: "givenByWork giving = spirit"
    and relationRule: "\<forall>agent w. performs agent w \<longrightarrow> relatedToGiver (givenByWork w) agent"
  shows "relatedToGiver spirit spirit"
proof -
  have gift: "\<exists>w. performs spirit w \<and> givenByWork w = spirit"
    by (rule the_spirits_self_giving_follows_from_the_common_external_operation[where father=father and son=son and spirit=spirit and giving=giving and performs=performs and givenByWork=givenByWork, OF sharedAct common recipient])
  show ?thesis using gift relationRule by metis
qed

lemma eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature:
  fixes early :: "'time"
    and proceeds gift :: "'time \<Rightarrow> bool"
    and given existsAt :: "'time \<Rightarrow> 'recipient \<Rightarrow> bool"
  assumes origin: "\<forall>t. proceeds t"
    and personalName: "\<forall>t. proceeds t \<longrightarrow> gift t"
    and noRecipient: "\<forall>p. \<not> existsAt early p"
    and giving: "\<forall>t p. given t p \<longrightarrow> existsAt t p"
  shows "(\<forall>t. gift t) \<and> (\<exists>t. gift t \<and> (\<forall>p. \<not> given t p))"
proof -
 have designation: "\<forall>t. gift t" using origin personalName by blast
 have antecedence: "\<exists>t. gift t \<and> (\<forall>p. \<not> given t p)"
  by (rule gift_can_precede_any_recipient[where early=early and gift=gift and given=given and existsAt=existsAt, OF designation noRecipient giving])
 show ?thesis using designation antecedence by blast
qed

lemma the_fathers_procession_clause_and_the_sons_breathing_supply_distinct_premises_for_the_two_source_names_in_the_gift_formula:
  fixes father son :: "'person"
    and breathSign :: "'sign"
    and personalGift :: "bool"
    and fromSource :: "'person \<Rightarrow> bool"
    and makes signifies :: "'person \<Rightarrow> 'sign \<Rightarrow> bool"
  assumes gift: "personalGift"
    and firstClause: "personalGift \<longrightarrow> fromSource father"
    and breathing: "makes son breathSign"
    and signMeaning: "signifies son breathSign"
    and signRule: "\<forall>p s. makes p s \<longrightarrow> signifies p s \<longrightarrow> fromSource p"
    and distinct: "son \<noteq> father"
  shows "(fromSource father \<and> fromSource son) \<and> \<not> (\<forall>p. fromSource p \<longrightarrow> p = father) \<and> (\<exists>candidate::'person \<Rightarrow> bool. candidate father \<and> \<not> candidate son)"
proof -
 have first: "fromSource father" using gift firstClause by blast
 note combined = the_sons_breathing_as_a_sign_of_procession_adds_a_premise_to_the_wording_about_the_father[where father=father and son=son and breath=breathSign and fromSource=fromSource and makes=makes and signifies=signifies, OF first breathing signMeaning signRule distinct]
 have alternative: "\<exists>candidate. candidate father \<and> \<not> candidate son" using distinct by (intro exI[of _ "\<lambda>x. x = father"]; simp)
 show ?thesis using combined alternative by blast
qed

lemma two_occasions_of_giving_the_same_spirit_do_not_make_the_physical_breath_the_personal_gift:
  fixes easter pentecost :: "'occasion"
    and spirit bodilyBreath :: "'gift"
    and givenAt :: "'occasion \<Rightarrow> 'gift"
    and bodily :: "'gift \<Rightarrow> bool"
  assumes days: "easter \<noteq> pentecost"
    and first: "givenAt easter = spirit"
    and second: "givenAt pentecost = spirit"
    and corporeal: "bodily bodilyBreath"
    and divine: "\<not> bodily spirit"
  shows "(\<exists>a b. a \<noteq> b \<and> givenAt a = givenAt b) \<and> bodilyBreath \<noteq> givenAt easter \<and> \<not> (\<forall>s t. givenAt s = givenAt t \<longrightarrow> s = t)"
proof -
 note oneGift = two_givings_of_the_spirit_need_not_be_two_personal_gifts[where earth=easter and heaven=pentecost and spirit=spirit and givenAt=givenAt, OF days first second]
 show ?thesis using oneGift days first second corporeal divine by metis
qed

lemma being_the_eternal_personal_gift_does_not_require_being_presently_given_even_when_the_two_verbs_have_the_same_object:
  fixes early :: "'time"
    and proceeds personalGift :: "'time \<Rightarrow> bool"
    and given donated existsAt :: "'time \<Rightarrow> 'recipient \<Rightarrow> bool"
  assumes origin: "\<forall>t. proceeds t"
    and nameByOrigin: "\<forall>t. proceeds t \<longrightarrow> personalGift t"
    and noCreature: "\<forall>p. \<not> existsAt early p"
    and reception: "\<forall>t p. given t p \<longrightarrow> existsAt t p"
    and synonyms: "\<forall>t p. given t p \<longleftrightarrow> donated t p"
  shows "(\<forall>t p. given t p \<longleftrightarrow> donated t p) \<and> (\<exists>t. personalGift t \<and> (\<forall>p. \<not> donated t p)) \<and> \<not> (\<forall>t. personalGift t \<longrightarrow> (\<exists>p. donated t p))"
proof -
 note timeless = eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature[where early=early and proceeds=proceeds and gift=personalGift and given=given and existsAt=existsAt, OF origin nameByOrigin noCreature reception]
 show ?thesis using timeless synonyms by blast
qed

lemma common_bestowability_of_son_and_spirit_cannot_alone_explain_why_gift_is_a_proper_name_of_the_spirit:
  fixes son spirit :: "'person"
    and bestowable begotten personalTitle :: "'person \<Rightarrow> bool"
  assumes first: "bestowable son \<and> begotten son"
    and second: "bestowable spirit \<and> \<not> begotten spirit"
    and proper: "personalTitle spirit"
    and reserved: "\<not> personalTitle son"
  shows "((\<exists>p. bestowable p \<and> begotten p) \<and> (\<exists>p. bestowable p \<and> \<not> begotten p)) \<and> \<not> (\<forall>p. bestowable p \<longrightarrow> personalTitle p) \<and> \<not> (\<forall>p q. (bestowable p \<longleftrightarrow> bestowable q) \<longrightarrow> (personalTitle p \<longleftrightarrow> personalTitle q))"
proof -
 note modes = being_bestowable_does_not_distinguish_the_personal_modes_of_origin[where son=son and spirit=spirit and bestowable=bestowable and begotten=begotten, OF first second]
 show ?thesis using modes first second proper reserved by blast
qed

lemma the_two_spirits_called_ours_are_distinguished_by_what_is_received_for_life_and_what_is_received_for_holiness:
  fixes natural sanctifying :: "'gift"
    and received ours forLife forHoliness :: "'gift \<Rightarrow> bool"
  assumes creation: "received natural \<and> forLife natural"
    and grace: "received sanctifying \<and> forHoliness sanctifying"
    and distinctEnd: "\<not> forLife sanctifying"
    and possessive: "\<forall>g. received g \<longrightarrow> ours g"
  shows "(ours natural \<and> ours sanctifying) \<and> natural \<noteq> sanctifying \<and> (\<exists>g. ours g \<and> forHoliness g \<and> \<not> forLife g) \<and> \<not> (\<forall>g. ours g \<longrightarrow> forLife g)"
  using assms by metis

lemma the_spirit_shared_with_the_elders_and_named_after_elijah_cannot_be_identified_with_each_prophets_individual_spirit:
  fixes moses elijah elder :: "'person"
    and gift :: "'spirit"
    and individual :: "'person \<Rightarrow> 'spirit"
    and receives calledSpiritOf :: "'person \<Rightarrow> 'spirit \<Rightarrow> bool"
  assumes mosaic: "receives moses gift"
    and prophetic: "receives elijah gift"
    and elders: "receives elder gift"
    and nameByGift: "\<forall>p s. receives p s \<longrightarrow> calledSpiritOf p s"
    and personal: "individual moses \<noteq> individual elijah"
  shows "(calledSpiritOf moses gift \<and> calledSpiritOf elijah gift \<and> receives elder gift) \<and> \<not> (\<forall>p s. calledSpiritOf p s \<longrightarrow> individual p = s)"
  using assms by metis

lemma the_possessive_of_the_spirit_as_received_and_the_name_gift_as_signifying_procession_have_different_termini:
  fixes father son recipient :: "'person"
    and source receives eternalTerm temporalTerm :: "'person \<Rightarrow> bool"
  assumes origins: "\<forall>p. source p \<longleftrightarrow> p = father \<or> p = son"
    and proper: "\<forall>p. eternalTerm p \<longleftrightarrow> source p"
    and bestowal: "receives recipient"
    and given: "\<forall>p. receives p \<longrightarrow> temporalTerm p"
    and creature: "recipient \<noteq> father \<and> recipient \<noteq> son"
  shows "(eternalTerm father \<and> eternalTerm son) \<and> (temporalTerm recipient \<and> \<not> eternalTerm recipient) \<and> \<not> (\<forall>p. temporalTerm p \<longrightarrow> eternalTerm p)"
  using assms by metis

lemma the_prayer_for_our_bread_can_name_the_given_son_by_his_benefit_without_referring_his_sonship_to_us:
  fixes father recipient son :: "'person"
    and givenTo sonOf nourishes breadFor :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes bestowal: "givenTo son recipient"
    and creature: "recipient \<noteq> father"
    and birth: "\<forall>p. sonOf son p \<longrightarrow> p = father"
    and food: "nourishes son recipient"
    and bread: "\<forall>x y. givenTo x y \<longrightarrow> nourishes x y \<longrightarrow> breadFor x y"
  shows "(givenTo son recipient \<and> breadFor son recipient \<and> \<not> sonOf son recipient) \<and> \<not> (\<forall>x y. breadFor x y \<longrightarrow> sonOf x y)"
proof -
 note title = beneficiary_is_not_the_begetter[where father=father and recipient=recipient and son=son and givenTo=givenTo and sonOf=sonOf, OF bestowal creature birth]
 show ?thesis using title food bread by blast
qed

lemma a_different_allotment_to_each_member_can_come_through_the_one_gift_all_members_possess:
  fixes first second :: "'person"
    and spirit :: "'gift"
    and personal portion :: "'person \<Rightarrow> 'gift"
    and givenThrough :: "'gift \<Rightarrow> 'gift \<Rightarrow> 'person \<Rightarrow> bool"
  assumes shared: "\<forall>p. personal p = spirit"
    and different: "portion first \<noteq> portion second"
    and through: "\<forall>p. givenThrough (personal p) (portion p) p"
  shows "(\<exists>a b. personal a = personal b \<and> portion a \<noteq> portion b) \<and> (\<forall>p. givenThrough spirit (portion p) p)"
proof -
 note varied = a_shared_personal_gift_need_not_make_individual_allotments_equal[where first=first and second=second and common=spirit and personalGift=personal and allotment=portion, OF shared[rule_format, of first] shared[rule_format, of second] different]
 show ?thesis using varied shared through by auto
qed

lemma the_same_relational_referent_can_be_implicit_in_the_name_spirit_and_explicit_in_the_name_gift:
  fixes spiritName giftName :: "'title"
    and denotes :: "'title \<Rightarrow> 'relation"
    and explicitlyRelative :: "'title \<Rightarrow> bool"
  assumes commonMeaning: "denotes spiritName = denotes giftName"
    and names: "\<not> explicitlyRelative spiritName \<and> explicitlyRelative giftName"
  shows "spiritName \<noteq> giftName \<and> \<not> (\<forall>x y. denotes x = denotes y \<longrightarrow> (explicitlyRelative x \<longleftrightarrow> explicitlyRelative y))"
using assms by auto

lemma two_options_about_having_been_given_before_creatures_are_distinguished_by_future_giving_and_present_reception:
  fixes early later :: "'stage"
    and person :: "'person"
    and proceeds gift :: "'stage \<Rightarrow> bool"
    and given existsAt :: "'stage \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "\<forall>t. proceeds t"
    and nameByOrigin: "\<forall>t. proceeds t \<longrightarrow> gift t"
    and noCreature: "\<forall>p. \<not> existsAt early p"
    and receiving: "\<forall>t p. given t p \<longrightarrow> existsAt t p"
    and eventual: "given later person"
  shows "(\<exists>t. gift t \<and> (\<forall>p. \<not> given t p)) \<and> (given later person \<and> gift later) \<and> early \<noteq> later"
proof -
 note lasting = eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature[where early=early and proceeds=proceeds and gift=gift and given=given and existsAt=existsAt, OF origin nameByOrigin noCreature receiving]
 show ?thesis using lasting eventual receiving[rule_format, OF eventual] noCreature[rule_format, of person] by auto
qed

lemma being_bestowable_to_us_does_not_make_the_son_a_gift_of_both_persons_in_the_spirits_manner_of_origin:
  fixes son spirit :: "'person"
    and bestowable begotten fromBoth properGift :: "'person \<Rightarrow> bool"
  assumes sonGift: "bestowable son \<and> begotten son"
    and spiritGift: "bestowable spirit \<and> \<not> begotten spirit"
    and origins: "\<not> fromBoth son \<and> fromBoth spirit"
    and criterion: "\<forall>x. properGift x \<longleftrightarrow> fromBoth x \<and> bestowable x"
  shows "((\<exists>x. bestowable x \<and> begotten x) \<and> (\<exists>x. bestowable x \<and> \<not> begotten x)) \<and> (properGift spirit \<and> \<not> properGift son) \<and> \<not> (\<forall>x. bestowable x \<longrightarrow> properGift x)"
proof -
 note contrasted = being_bestowable_does_not_distinguish_the_personal_modes_of_origin[OF sonGift spiritGift]
 show ?thesis using contrasted sonGift spiritGift origins criterion[rule_format, of son] criterion[rule_format, of spirit] by blast
qed

lemma the_spirits_preexisting_substance_refutes_the_claim_that_his_very_being_is_received_only_when_given_to_a_creature:
  fixes prior :: "'time"
    and spiritExists :: "'time \<Rightarrow> bool"
    and given existsAt :: "'time \<Rightarrow> 'person \<Rightarrow> bool"
  assumes preexists: "spiritExists prior"
    and noneYet: "\<forall>p. \<not> existsAt prior p"
    and reception: "\<forall>t p. given t p \<longrightarrow> existsAt t p"
  shows "(spiritExists prior \<and> (\<forall>p. \<not> given prior p)) \<and> \<not> (\<forall>t. spiritExists t \<longrightarrow> (\<exists>p. given t p))"
using assms by auto

lemma eternal_communication_of_essence_through_birth_and_procession_does_not_make_the_spirit_a_son:
  fixes son spirit :: "'person"
    and eternalNature unchanged begotten fromAnother :: "'person \<Rightarrow> bool"
  assumes nativity: "eternalNature son \<and> unchanged son \<and> begotten son"
    and procession: "eternalNature spirit \<and> unchanged spirit \<and> fromAnother spirit"
    and mode: "\<not> begotten spirit"
  shows "(eternalNature son \<and> eternalNature spirit \<and> unchanged son \<and> unchanged spirit) \<and> \<not> (\<forall>p. eternalNature p \<longrightarrow> begotten p) \<and> \<not> (\<forall>p. \<not> begotten p \<longrightarrow> \<not> fromAnother p)"
using assms by auto

lemma the_origin_through_which_the_person_has_divinity_does_not_give_the_personal_title_to_every_bearer_of_that_divinity:
  fixes father son spirit :: "'person"
    and divine isSon isGift :: "'person \<Rightarrow> bool"
  assumes commonNature: "divine father \<and> divine son \<and> divine spirit"
    and fatherhood: "\<not> isSon father \<and> \<not> isGift father"
    and nativity: "isSon son"
    and procession: "isGift spirit"
  shows "(divine son \<and> isSon son \<and> divine spirit \<and> isGift spirit) \<and> \<not> (\<forall>p. divine p \<longrightarrow> isSon p) \<and> \<not> (\<forall>p. divine p \<longrightarrow> isGift p)"
proof -
 note distinction = common_divinity_does_not_give_every_bearer_the_name_son[where father=father and hasDivinity=divine and isSon=isSon, OF commonNature[THEN conjunct1] fatherhood[THEN conjunct1]]
 show ?thesis using distinction commonNature fatherhood nativity procession by blast
qed

lemma the_communication_of_the_whole_nature_keeps_the_nature_one_while_preserving_the_distinct_origins_of_son_and_spirit:
  fixes father son spirit :: "'person"
    and wholeNature :: "'person \<Rightarrow> 'nature"
    and born :: "'person \<Rightarrow> bool"
  assumes generation: "wholeNature son = wholeNature father"
    and procession: "wholeNature spirit = wholeNature father"
    and origins: "born son \<and> \<not> born spirit"
  shows "wholeNature son = wholeNature spirit \<and> son \<noteq> spirit \<and> \<not> (\<forall>x y. wholeNature x = wholeNature y \<longrightarrow> x = y)"
using assms by auto

lemma hilarys_exclusion_of_severance_and_stretching_in_the_sons_birth_supports_a_separate_scholastic_application_to_procession:
  fixes nativity procession :: "'mode"
    and intact extended loses requiresLoss requiresStretch :: "'mode \<Rightarrow> bool"
  assumes full: "intact nativity \<and> intact procession"
    and unchanged: "\<forall>m. intact m \<longrightarrow> \<not> loses m"
    and unextended: "\<not> extended nativity \<and> \<not> extended procession"
    and severance: "\<forall>m. requiresLoss m \<longrightarrow> loses m"
    and stretch: "\<forall>m. requiresStretch m \<longrightarrow> extended m"
  shows "(\<not> requiresLoss nativity \<and> \<not> requiresStretch nativity) \<and> (\<not> requiresLoss procession \<and> \<not> requiresStretch procession)"
using assms by auto

lemma being_of_the_giver_and_of_the_recipients_can_belong_to_one_gift_without_making_the_recipients_its_givers:
  fixes giver beneficiary :: "'person"
    and salvation :: "'gift"
    and gave received :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
    and isOf :: "'gift \<Rightarrow> 'person \<Rightarrow> bool"
  assumes giving: "gave giver salvation"
    and receipt: "received beneficiary salvation"
    and different: "\<not> gave beneficiary salvation"
    and source: "\<forall>p g. gave p g \<longrightarrow> isOf g p"
    and grantee: "\<forall>p g. received p g \<longrightarrow> isOf g p"
  shows "(isOf salvation giver \<and> isOf salvation beneficiary) \<and> giver \<noteq> beneficiary \<and> \<not> (\<forall>p. isOf salvation p \<longrightarrow> gave p salvation)"
proof -
 have one: "isOf salvation giver" using source[rule_format, OF giving] .
 have two: "isOf salvation beneficiary" using grantee[rule_format, OF receipt] .
 show ?thesis using one two giving different by blast
qed

lemma an_unchanged_divine_gift_can_acquire_a_new_temporal_reference_when_a_recipient_first_receives_it:
  fixes early later :: "'time"
    and nature :: "'time \<Rightarrow> 'nature"
    and receives relativeGift :: "'time \<Rightarrow> bool"
  assumes fixed: "nature early = nature later"
    and before: "\<not> receives early"
    and after: "receives later"
    and nameByReceipt: "\<forall>t. relativeGift t \<longleftrightarrow> receives t"
  shows "(\<not> relativeGift early \<and> relativeGift later) \<and> \<not> (\<forall>x y. nature x = nature y \<longrightarrow> (relativeGift x \<longleftrightarrow> relativeGift y))"
using assms by auto

lemma sharing_the_word_spirit_does_not_transfer_the_recipient_possessive_to_the_proper_title_holy_spirit:
  fixes ordinary fullName :: "'expression"
    and recipient :: "'person"
    and refers :: "'expression \<Rightarrow> 'spirit"
    and allowed :: "'expression \<Rightarrow> 'person \<Rightarrow> bool"
  assumes oneSpirit: "refers ordinary = refers fullName"
    and usage: "allowed ordinary recipient \<and> \<not> allowed fullName recipient"
  shows "ordinary \<noteq> fullName \<and> \<not> (\<forall>x y. refers x = refers y \<longrightarrow> (allowed x recipient \<longleftrightarrow> allowed y recipient))"
using assms by auto

lemma the_self_relation_proposed_under_the_rule_of_temporal_giving_is_distinct_from_self_origin:
  fixes spirit :: "'person"
    and gives giverReference originates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes selfGift: "gives spirit spirit"
    and referenceRule: "\<forall>p q. gives p q \<longrightarrow> giverReference q p"
    and noSelfOrigin: "\<forall>p. \<not> originates p p"
  shows "giverReference spirit spirit \<and> \<not> originates spirit spirit \<and> \<not> (\<forall>p q. giverReference p q \<longrightarrow> originates p q)"
proof -
 note proposal = the_deferred_argument_from_self_giving_yields_a_self_relation[where spirit=spirit and gives=gives and relatedToGiver=giverReference, OF selfGift referenceRule]
 show ?thesis using proposal noSelfOrigin[rule_format, of spirit] by blast
qed

end
