theory Lombard_Fullness_And_Scope_Of_Wisdom_Arguments
  imports Lombard_Creation_And_Impeccability_Arguments
begin

lemma the_members_can_receive_similar_grace_without_possessing_the_heads_identical_gift:
  fixes head members :: "'gift"
    and like :: "'gift \<Rightarrow> 'gift \<Rightarrow> bool"
    and measured :: "'gift \<Rightarrow> bool"
  assumes participation: "like members head"
    and limited: "measured members"
    and full: "\<not> measured head"
  shows "like members head \<and> members \<noteq> head"
  using assms by metis

lemma the_subject_of_a_changing_manifestation_is_not_thereby_changing_in_divine_wisdom:
  fixes divine human :: "'wisdom"
    and christ :: "'person"
    and wiseBy :: "'person \<Rightarrow> 'wisdom \<Rightarrow> bool"
    and mayChange :: "'wisdom \<Rightarrow> bool"
  assumes both: "wiseBy christ divine \<and> wiseBy christ human"
    and immutability: "\<not> mayChange divine"
    and creaturely: "mayChange human"
  shows "divine \<noteq> human \<and> (\<exists>p. wiseBy p divine \<and> wiseBy p human)"
  using assms by metis

lemma coextensive_knowledge_does_not_require_equal_clarity_of_knowing:
  fixes god soul :: "'knower"
    and object :: "'object"
    and knows :: "'knower \<Rightarrow> 'object \<Rightarrow> bool"
    and clarity :: "'knower \<Rightarrow> 'object \<Rightarrow> nat"
  assumes scope: "\<forall>x. knows soul x \<longleftrightarrow> knows god x"
    and superior: "clarity soul object < clarity god object"
  shows "(\<forall>x. knows soul x \<longleftrightarrow> knows god x) \<and> \<not> (\<forall>x. clarity soul x = clarity god x)"
  using scope superior by (metis less_irrefl)

lemma the_scope_of_christs_knowledge_transfers_to_his_soul_under_the_stated_principle:
  fixes christ :: "'person"
    and soulOf :: "'person \<Rightarrow> 'soul"
    and knows :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
    and grasps :: "'soul \<Rightarrow> 'object \<Rightarrow> bool"
  assumes personally: "\<forall>x. knows christ x"
    and principle: "\<forall>p x. knows p x \<longrightarrow> grasps (soulOf p) x"
  shows "\<forall>x. grasps (soulOf christ) x"
  using assms by metis

lemma the_temporal_human_description_does_not_date_the_persons_divine_power:
  fixes early late :: "'time"
    and power human :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. power t"
    and before: "\<not> human early"
    and union: "human late"
  shows "(power late \<and> human late) \<and> (power early \<and> \<not> human early)"
  using assms by metis

lemma knowing_what_the_creator_does_does_not_confer_the_power_to_do_it:
  fixes creation :: "'work"
    and godKnows soulKnows soulCan :: "'work \<Rightarrow> bool"
  assumes science: "\<forall>w. godKnows w \<longrightarrow> soulKnows w"
    and creationKnown: "godKnows creation"
    and creature: "\<not> soulCan creation"
  shows "soulKnows creation \<and> \<not> (\<forall>w. soulKnows w \<longrightarrow> soulCan w)"
  using assms by metis

lemma the_begotten_wisdom_reading_can_designate_the_son_while_the_three_persons_share_one_essential_wisdom:
  fixes father son spirit :: "'person"
    and begottenWisdom word :: "'expression"
    and refers :: "'expression \<Rightarrow> 'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and wise :: "'nature \<Rightarrow> bool"
    and begotten :: "'person \<Rightarrow> bool"
  assumes title: "refers begottenWisdom = son"
    and wordName: "refers word = son"
    and birth: "begotten son"
    and common: "nature son = nature father"
    and allThree: "nature spirit = nature son"
    and wisdom: "wise (nature son)"
    and paternity: "\<not> begotten father"
  shows "(refers begottenWisdom = son \<and> begotten (refers begottenWisdom)) \<and> (wise (nature father) \<and> wise (nature spirit)) \<and> (nature father = nature son \<and> nature son = nature spirit) \<and> \<not> (\<forall>p. wise (nature p) \<longrightarrow> begotten p)"
proof -
  have earlier: "refers begottenWisdom = refers word \<and> begotten (refers begottenWisdom) \<and> wise (nature father) \<and> \<not> (\<forall>x. wise (nature x) \<longrightarrow> begotten x)"
    by (rule born_wisdom_can_denominate_the_begotten_person_while_wisdom_itself_is_essential[where father=father and son=son and bornWisdom=begottenWisdom and word=word and refers=refers and nature=nature and wise=wise and begotten=begotten, OF title wordName birth common wisdom paternity])
  show ?thesis using earlier wordName allThree common wisdom by auto
qed

lemma the_unbegotten_wisdom_reading_distinguishes_the_fathers_personal_designation_from_the_wisdom_common_to_all_three:
  fixes father son spirit :: "'person"
    and commonWisdom :: "'wisdom"
    and essentialWisdom :: "'person \<Rightarrow> 'wisdom"
    and unbegotten :: "'person \<Rightarrow> bool"
  assumes fatherName: "unbegotten father"
    and sonFromFather: "\<not> unbegotten son"
    and first: "essentialWisdom father = commonWisdom"
    and second: "essentialWisdom son = commonWisdom"
    and third: "essentialWisdom spirit = commonWisdom"
  shows "(essentialWisdom father = essentialWisdom son \<and> essentialWisdom son = essentialWisdom spirit) \<and> father \<noteq> son \<and> \<not> (\<forall>a b. essentialWisdom a = essentialWisdom b \<longrightarrow> unbegotten a \<longrightarrow> unbegotten b)"
  using assms by metis

lemma the_inference_from_growth_to_a_human_intellect_requires_excluding_the_divine_intellect_from_change:
  fixes growing human divine :: "'intellect"
    and changes isAssumed :: "'intellect \<Rightarrow> bool"
  assumes alternatives: "growing = human \<or> growing = divine"
    and growth: "changes growing"
    and immutability: "\<not> changes divine"
    and inChrist: "isAssumed growing"
  shows "growing = human \<and> isAssumed human \<and> growing \<noteq> divine"
  using assms by metis

lemma the_objection_locates_new_omnipotence_in_the_soul_only_under_its_unqualified_reading_of_reception:
  fixes person nature soul flesh :: "'subject"
    and newlyReceives alwaysHas :: "'subject \<Rightarrow> bool"
  assumes firstFork: "newlyReceives person \<or> newlyReceives nature"
    and continuity: "alwaysHas person"
    and novelty: "\<forall>s. newlyReceives s \<longrightarrow> \<not> alwaysHas s"
    and secondFork: "newlyReceives nature \<longrightarrow> newlyReceives soul \<or> newlyReceives flesh"
    and bodilyLimit: "\<not> newlyReceives flesh"
  shows "(\<not> newlyReceives person \<and> newlyReceives nature) \<and> newlyReceives soul"
  using assms by metis

lemma a_newly_true_human_description_of_the_omnipotent_person_does_not_require_new_possession_of_omnipotence:
  fixes early late :: "'time"
    and power human :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. power t"
    and before: "\<not> human early"
    and union: "human late"
  shows "((\<not> (human early \<and> power early)) \<and> (human late \<and> power late)) \<and> \<not> (\<not> power early \<and> power late)"
proof -
  have stages: "(power late \<and> human late) \<and> (power early \<and> \<not> human early)"
    by (rule the_temporal_human_description_does_not_date_the_persons_divine_power[where early=early and late=late and power=power and human=human, OF eternal before union])
  show ?thesis using stages by blast
qed

lemma the_man_encompassed_in_the_womb_can_be_complete_in_humanity_and_wisdom_before_adult_bodily_development:
  fixes beginning later :: "'time"
    and united visible rationalSoul flesh fullWisdom fullGrace bodilyMaturity :: "'time \<Rightarrow> bool"
    and before :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes first: "united beginning"
    and small: "\<not> visible beginning"
    and developed: "visible later"
    and sequence: "before beginning later"
    and humanity: "rationalSoul beginning \<and> flesh beginning"
    and gift: "fullWisdom beginning \<and> fullGrace beginning"
    and bodily: "\<forall>t. bodilyMaturity t \<longrightarrow> visible t"
  shows "(rationalSoul beginning \<and> flesh beginning \<and> fullWisdom beginning \<and> fullGrace beginning) \<and> (\<not> bodilyMaturity beginning \<and> before beginning later \<and> visible later) \<and> \<not> (\<forall>t. united t \<longrightarrow> visible t)"
proof -
 have stages: "(before beginning later \<and> visible later) \<and> \<not> (\<forall>t. united t \<longrightarrow> visible t)"
   by (rule later_visibility_of_members_does_not_postpone_their_assumption[where beginning=beginning and later=later and united=united and visible=visible and before=before, OF first small developed sequence])
 show ?thesis using stages humanity gift small bodily by blast
qed

lemma the_later_disclosure_of_wisdom_can_enrich_the_hearers_and_move_them_to_praise_without_first_enriching_the_teacher:
  fixes wisdom :: "'gift"
    and early later :: "'time"
    and presentAtConception shownLater firstAcquiredLater :: "'gift \<Rightarrow> bool"
    and disclosedToHearers gainByHearing movedToPraise :: "'time \<Rightarrow> bool"
  assumes fullness: "presentAtConception wisdom"
    and appearance: "shownLater wisdom"
    and newness: "\<forall>g. firstAcquiredLater g \<longrightarrow> \<not> presentAtConception g"
    and reserve: "\<not> disclosedToHearers early"
    and publicly: "disclosedToHearers later"
    and fruit: "\<forall>t. disclosedToHearers t \<longrightarrow> gainByHearing t"
    and worship: "\<forall>t. gainByHearing t \<longrightarrow> movedToPraise t"
  shows "(shownLater wisdom \<and> \<not> firstAcquiredLater wisdom) \<and> (\<not> disclosedToHearers early \<and> disclosedToHearers later) \<and> (gainByHearing later \<and> movedToPraise later)"
proof -
 have teacher: "shownLater wisdom \<and> \<not> firstAcquiredLater wisdom"
   by (rule later_manifestation_need_not_be_new_acquisition[where wisdom=wisdom and presentAtConception=presentAtConception and shownLater=shownLater and firstAcquiredLater=firstAcquiredLater, OF fullness appearance newness])
 show ?thesis using teacher reserve publicly fruit worship by blast
qed

lemma the_infants_failure_to_call_his_parents_does_not_settle_whether_he_recognizes_them:
  fixes father mother :: "'person"
    and includedInInfantKnowledge recognizes calls :: "'person \<Rightarrow> bool"
  assumes paternal: "includedInInfantKnowledge father"
    and maternal: "includedInInfantKnowledge mother"
    and fullness: "\<forall>p. includedInInfantKnowledge p \<longrightarrow> recognizes p"
    and beforeSpeech: "\<not> calls father \<and> \<not> calls mother"
  shows "(recognizes father \<and> \<not> calls father) \<and> (recognizes mother \<and> \<not> calls mother) \<and> \<not> (\<forall>p. \<not> calls p \<longrightarrow> \<not> recognizes p)"
  using assms by blast

lemma the_attribution_of_a_human_intellect_in_ambroses_argument_does_not_multiply_the_person_who_knows:
  fixes growing human divine :: "'intellect"
    and christ :: "'person"
    and changes assumed :: "'intellect \<Rightarrow> bool"
    and knower :: "'intellect \<Rightarrow> 'person"
  assumes alternatives: "growing = human \<or> growing = divine"
    and difference: "changes growing"
    and immutability: "\<not> changes divine"
    and inChrist: "assumed growing"
    and humanBearer: "knower human = christ"
    and divineBearer: "knower divine = christ"
  shows "(assumed human \<and> human \<noteq> divine) \<and> knower human = knower divine \<and> \<not> (\<forall>i j. i \<noteq> j \<longrightarrow> knower i \<noteq> knower j)"
proof -
 have earlier: "growing = human \<and> assumed human \<and> growing \<noteq> divine"
   by (rule the_inference_from_growth_to_a_human_intellect_requires_excluding_the_divine_intellect_from_change[where growing=growing and human=human and divine=divine and changes=changes and isAssumed=assumed, OF alternatives difference immutability inChrist])
 show ?thesis using earlier humanBearer divineBearer by metis
qed

end
