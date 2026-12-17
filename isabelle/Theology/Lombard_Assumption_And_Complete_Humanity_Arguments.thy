theory Lombard_Assumption_And_Complete_Humanity_Arguments
  imports Lombard_Granted_Power_And_Resistance_Arguments
begin

lemma visible_manifestation_of_the_father_does_not_make_him_the_one_sent:
  fixes father son :: "'person"
    and known fromAnother sent :: "'person \<Rightarrow> bool"
  assumes manifest: "known father"
    and underived: "\<not> fromAnother father"
    and origin: "\<forall>p. sent p \<longrightarrow> fromAnother p"
    and mission: "sent son"
  shows "(\<exists>p. known p \<and> \<not> sent p) \<and> son \<noteq> father"
proof (rule conjI)
  show "\<exists>p. known p \<and> \<not> sent p"
    by (rule being_made_known_is_insufficient_to_call_the_father_sent[where father=father and known=known and fromAnother=fromAnother and sent=sent, OF manifest underived origin])
  show "son \<noteq> father" using underived origin mission by metis
qed

lemma one_filial_subject_by_both_births_is_compatible_with_another_possible_incarnation:
  fixes eternalSon child father :: "'person"
    and incarnate possible :: "'person \<Rightarrow> bool"
  assumes birth: "child = eternalSon"
    and event: "incarnate child"
    and unique: "\<forall>p. incarnate p \<longrightarrow> p = eternalSon"
    and persons: "father \<noteq> eternalSon"
    and capacity: "possible father"
  shows "incarnate eternalSon \<and> (\<exists>p. possible p \<and> \<not> incarnate p)"
  using assms by metis

lemma all_three_can_effect_an_assumption_with_one_personal_recipient:
  fixes father son spirit :: "'person"
    and effectsUnion :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes agents: "\<forall>p. effectsUnion p son"
    and oneRecipient: "\<forall>p q. effectsUnion p q \<longrightarrow> q = son"
    and persons: "father \<noteq> son"
  shows "(effectsUnion father son \<and> effectsUnion spirit son) \<and> \<not> (\<forall>p q. effectsUnion p q \<longrightarrow> effectsUnion p p)"
  using assms by metis

lemma a_merely_simulated_body_cannot_supply_the_assumed_constituents_of_human_healing:
  fixes body mind :: "'constituent"
    and humanPart healed assumed :: "'constituent \<Rightarrow> bool"
    and simulation :: "bool"
  assumes flesh: "humanPart body"
    and soul: "humanPart mind"
    and whole: "\<forall>c. humanPart c \<longrightarrow> healed c"
    and remedy: "\<forall>c. healed c \<longrightarrow> assumed c"
    and mereImage: "simulation \<longrightarrow> \<not> assumed body"
  shows "(assumed body \<and> assumed mind) \<and> \<not> simulation"
proof -
  have both: "assumed body \<and> assumed mind"
    by (rule whole_human_healing_requires_flesh_and_soul[where flesh=body and soul=mind and humanPart=humanPart and healed=healed and assumed=assumed, OF flesh soul whole remedy])
  show ?thesis using both mereImage by blast
qed

lemma mediation_by_the_soul_does_not_put_its_assumption_at_an_earlier_time:
  fixes conception soulUnion fleshUnion :: "'time"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes soul: "soulUnion = conception"
    and body: "fleshUnion = conception"
    and irreflexive: "\<forall>t. \<not> earlier t t"
  shows "soulUnion = fleshUnion \<and> \<not> earlier soulUnion fleshUnion"
  using assms by metis

lemma each_person_assuming_for_himself_would_divide_the_work_by_its_recipient:
  fixes father son :: "'person"
    and work :: "'person \<Rightarrow> 'work"
    and recipient :: "'work \<Rightarrow> 'person"
  assumes proper: "father \<noteq> son"
    and oneOperation: "work father = work son"
  shows "\<not> (recipient (work father) = father \<and> recipient (work son) = son)"
  using assms by metis

lemma one_account_of_human_nature_does_not_identify_the_constituents_of_each_human_being:
  fixes first second :: "'person"
    and soul body :: "'constituent"
    and kind :: "'person \<Rightarrow> 'species"
    and has :: "'person \<Rightarrow> 'constituent \<Rightarrow> bool"
  assumes twoPeople: "first \<noteq> second"
    and common: "kind first = kind second"
    and composition: "\<forall>p. has p soul \<and> has p body"
    and distinct: "soul \<noteq> body"
  shows "(\<exists>x y. x \<noteq> y \<and> kind x = kind y) \<and> (\<exists>x y. x \<noteq> y \<and> has first x \<and> has first y)"
  using assms by metis

lemma contact_with_an_unclean_object_does_not_alone_entail_defilement:
  fixes ray impurity :: "'reality"
    and touches :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and unclean :: "'reality \<Rightarrow> bool"
  assumes contact: "touches ray impurity"
    and filth: "unclean impurity"
    and remainsClean: "\<not> unclean ray"
  shows "\<not> (\<forall>x y. touches x y \<longrightarrow> unclean y \<longrightarrow> unclean x)"
  using assms by metis

lemma damascenes_unique_incarnate_subject_excludes_reading_christ_as_a_common_species_of_incarnate_persons:
  fixes christ :: "'person"
    and incarnate :: "'person \<Rightarrow> bool"
  assumes unionHere: "incarnate christ"
    and unique: "\<forall>p. incarnate p \<longrightarrow> p = christ"
  shows "(\<exists>p. incarnate p) \<and> \<not> (\<exists>p q. incarnate p \<and> incarnate q \<and> p \<noteq> q)"
  using assms by metis

lemma the_wisdom_through_whom_the_lost_image_bearer_was_made_is_the_one_who_recovers_it:
  fixes wisdom :: "'agent"
    and human :: "'creature"
    and createsThrough recovers :: "'agent \<Rightarrow> 'creature \<Rightarrow> bool"
    and carriesLamp :: "'agent \<Rightarrow> bool"
    and lost marked :: "'creature \<Rightarrow> bool"
  assumes creation: "createsThrough wisdom human"
    and image: "marked human"
    and loss: "lost human"
    and lamp: "\<forall>p. carriesLamp p \<longrightarrow> p = wisdom"
    and finding: "\<exists>p. carriesLamp p \<and> recovers p human"
  shows "(createsThrough wisdom human \<and> recovers wisdom human) \<and> (lost human \<and> marked human) \<and> (\<exists>p. carriesLamp p \<and> createsThrough p human \<and> recovers p human)"
  using assms by blast

lemma the_royal_imprint_can_identify_the_lost_coin_before_the_likeness_signified_by_its_recovery_is_restored:
  fixes fallen restored :: "'stage"
    and bearsImprint estranged likenessRenewed :: "'stage \<Rightarrow> bool"
  assumes royal: "bearsImprint fallen"
    and separation: "estranged fallen"
    and recovery: "likenessRenewed restored"
    and healing: "\<forall>s. likenessRenewed s \<longrightarrow> \<not> estranged s"
  shows "(bearsImprint fallen \<and> \<not> likenessRenewed fallen) \<and> \<not> estranged restored \<and> fallen \<noteq> restored"
  using assms by blast

lemma the_baptist_can_recognize_the_incarnation_without_being_able_to_unfold_for_others_the_manner_of_the_union:
  fixes baptist :: "'person"
    and fact manner :: "'subject"
    and holy :: "'person \<Rightarrow> bool"
    and recognizes canInvestigate canUnfold :: "'person \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes fromWomb: "holy baptist"
    and prophecy: "recognizes baptist fact"
    and confessed: "\<not> canInvestigate baptist manner"
    and explanation: "\<forall>p t. canUnfold p t \<longrightarrow> canInvestigate p t"
  shows "(holy baptist \<and> recognizes baptist fact \<and> \<not> canUnfold baptist manner) \<and> \<not> (\<forall>p. holy p \<longrightarrow> recognizes p fact \<longrightarrow> canUnfold p manner)"
  using assms by metis

lemma requiring_rational_mediation_for_a_fitting_union_with_flesh_does_not_put_the_souls_assumption_before_the_bodys:
  fixes body :: "'body"
    and first soulUnion fleshUnion :: "'time"
    and fits :: "'body \<Rightarrow> bool"
    and mediates :: "'soul \<Rightarrow> 'body \<Rightarrow> bool"
    and rational :: "'soul \<Rightarrow> bool"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes actual: "fits body"
    and fitness: "\<forall>b. fits b \<longrightarrow> (\<exists>s. rational s \<and> mediates s b)"
    and mind: "soulUnion = first"
    and flesh: "fleshUnion = first"
    and irreflexive: "\<forall>t. \<not> earlier t t"
  shows "(\<exists>s. rational s \<and> mediates s body) \<and> (\<forall>b. (\<forall>s. rational s \<longrightarrow> \<not> mediates s b) \<longrightarrow> \<not> fits b) \<and> (soulUnion = fleshUnion \<and> \<not> earlier soulUnion fleshUnion)"
proof -
 note whenBoth = mediation_by_the_soul_does_not_put_its_assumption_at_an_earlier_time[where conception=first and soulUnion=soulUnion and fleshUnion=fleshUnion and earlier=earlier, OF mind flesh irreflexive]
 show ?thesis using whenBoth actual fitness by blast
qed

lemma the_spirit_and_the_lower_soul_can_differ_in_their_operations_while_belonging_to_one_and_the_same_soul:
  fixes higher lower :: "'power"
    and bearer :: "'power \<Rightarrow> 'soul"
    and reachesByIntellect :: "'power \<Rightarrow> bool"
  assumes oneSoul: "bearer higher = bearer lower"
    and intellect: "reachesByIntellect higher"
    and sense: "\<not> reachesByIntellect lower"
  shows "(higher \<noteq> lower \<and> bearer higher = bearer lower) \<and> \<not> (\<forall>x y. bearer x = bearer y \<longrightarrow> (reachesByIntellect x \<longleftrightarrow> reachesByIntellect y)) \<and> \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> bearer x \<noteq> bearer y)"
  using assms by metis

lemma the_three_persons_can_prepare_the_form_of_the_servant_while_the_son_alone_is_the_mediator_in_both_natures:
  fixes father son spirit :: "'person"
    and effectsUnion :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and isMediator divine human :: "'person \<Rightarrow> bool"
  assumes operation: "\<forall>p. effectsUnion p son"
    and recipient: "\<forall>p q. effectsUnion p q \<longrightarrow> q = son"
    and apart: "father \<noteq> son"
    and mediation: "isMediator son"
    and both: "\<forall>p. isMediator p \<longrightarrow> divine p \<and> human p"
    and needsAssumption: "\<forall>p. isMediator p \<longrightarrow> effectsUnion p p"
  shows "(effectsUnion father son \<and> effectsUnion spirit son) \<and> (isMediator son \<and> divine son \<and> human son) \<and> (\<forall>p. isMediator p \<longrightarrow> p = son) \<and> \<not> isMediator father"
proof -
 note agents = all_three_can_effect_an_assumption_with_one_personal_recipient[where father=father and son=son and spirit=spirit and effectsUnion=effectsUnion, OF operation recipient apart]
 show ?thesis using agents recipient apart mediation both needsAssumption by blast
qed

lemma gregorys_immediate_unity_excludes_the_history_of_a_merely_human_child_later_promoted_to_divinity_by_merit:
  fixes conception :: "'time"
    and before :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and human divineByPerson :: "'time \<Rightarrow> bool"
  assumes initialHuman: "human conception"
    and immediate: "divineByPerson conception"
    and first: "\<forall>t. human t \<longrightarrow> \<not> before t conception"
  shows "(human conception \<and> divineByPerson conception) \<and> \<not> (\<exists>start promotion. human start \<and> \<not> divineByPerson start \<and> (start = conception \<or> before start conception) \<and> before start promotion)"
  using assms by metis

lemma the_profession_of_one_son_in_two_complete_natures_requires_both_the_soul_and_the_body_under_the_name_of_assumed_humanity:
  fixes son :: "'person"
    and deity humanity :: "'nature"
    and soul body :: "'part"
    and borneBy :: "'nature \<Rightarrow> 'person"
    and complete assumed :: "'nature \<Rightarrow> bool"
    and constitutes :: "'nature \<Rightarrow> 'part \<Rightarrow> bool"
    and assumedPart :: "'part \<Rightarrow> bool"
  assumes one: "borneBy deity = son \<and> borneBy humanity = son"
    and natures: "deity \<noteq> humanity"
    and whole: "complete humanity \<and> assumed humanity"
    and parts: "constitutes humanity soul \<and> constitutes humanity body"
    and inclusion: "\<forall>n p. complete n \<longrightarrow> assumed n \<longrightarrow> constitutes n p \<longrightarrow> assumedPart p"
  shows "(borneBy deity = borneBy humanity \<and> deity \<noteq> humanity) \<and> (assumedPart soul \<and> assumedPart body) \<and> \<not> (\<forall>x y. borneBy x = borneBy y \<longrightarrow> x = y)"
  using assms by metis

lemma the_two_uses_of_the_profession_exclude_inferring_either_personal_identity_from_shared_nature_or_natural_identity_from_one_person:
  fixes father son spirit :: "'person"
    and divine human :: "'nature"
    and soul body :: "'part"
    and nature :: "'person \<Rightarrow> 'nature"
    and paternal :: "'name"
    and mark :: "'person \<Rightarrow> 'name"
    and common :: "'name \<Rightarrow> bool"
    and essential :: "'nature \<Rightarrow> 'name \<Rightarrow> bool"
    and said :: "'person \<Rightarrow> 'name \<Rightarrow> bool"
    and borneBy :: "'nature \<Rightarrow> 'person"
    and complete assumed :: "'nature \<Rightarrow> bool"
    and constitutes :: "'nature \<Rightarrow> 'part \<Rightarrow> bool"
    and assumedPart :: "'part \<Rightarrow> bool"
  assumes unity: "nature father = nature son \<and> nature son = nature spirit"
    and marks: "mark father \<noteq> mark son"
    and usage: "\<forall>p n. common n \<longrightarrow> (said p n \<longleftrightarrow> essential (nature p) n)"
    and proper: "\<forall>p. said p paternal \<longleftrightarrow> mark p = mark father"
    and one: "borneBy divine = son \<and> borneBy human = son"
    and natures: "divine \<noteq> human"
    and whole: "complete human \<and> assumed human"
    and parts: "constitutes human soul \<and> constitutes human body"
    and inclusion: "\<forall>n p. complete n \<longrightarrow> assumed n \<longrightarrow> constitutes n p \<longrightarrow> assumedPart p"
  shows "(\<not> (\<forall>x y. nature x = nature y \<longrightarrow> x = y)) \<and> (\<not> (\<forall>x y. borneBy x = borneBy y \<longrightarrow> x = y)) \<and> (assumedPart soul \<and> assumedPart body)"
proof -
 note trinity = the_exception_for_personal_names_in_the_profession_of_faith_prevents_transferring_paternity_with_common_divine_predicates[where father=father and son=son and spirit=spirit and nature=nature and paternal=paternal and mark=mark and common=common and essential=essential and said=said, OF unity marks usage proper]
 note incarnation = the_profession_of_one_son_in_two_complete_natures_requires_both_the_soul_and_the_body_under_the_name_of_assumed_humanity[where son=son and deity=divine and humanity=human and soul=soul and body=body and borneBy=borneBy and complete=complete and assumed=assumed and constitutes=constitutes and assumedPart=assumedPart, OF one natures whole parts inclusion]
 show ?thesis using trinity incarnation by blast
qed

end
