theory One_Recipient_And_The_Grounds_Of_Honor
  imports Lombard_Adoration_And_Natural_Sonship_Arguments Worship_And_Mediation Subjection_And_Prayer
begin

lemma the_two_unities_of_honor_place_their_quantifiers_over_different_terms:
  fixes father son spirit :: "'person"
    and deity createdGrace :: "'ground"
    and groundsHonor :: "'person \<Rightarrow> 'ground \<Rightarrow> bool"
    and christRecipient :: "'ground \<Rightarrow> 'person"
  assumes three: "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
    and common: "groundsHonor father deity \<and> groundsHonor son deity \<and> groundsHonor spirit deity"
    and human: "christRecipient createdGrace = son"
    and divine: "christRecipient deity = son"
    and different: "createdGrace \<noteq> deity"
  shows "((\<forall> p. p = christRecipient createdGrace \<or> p = christRecipient deity \<longleftrightarrow> p = son)) \<and> createdGrace \<noteq> deity \<and> ((\<exists> a b c. a \<noteq> b \<and> b \<noteq> c \<and> a \<noteq> c \<and> groundsHonor a deity \<and> groundsHonor b deity \<and> groundsHonor c deity)) \<and> \<not> ((\<forall> a b g. groundsHonor a g \<longrightarrow> groundsHonor b g \<longrightarrow> a = b))"
proof -
  have h: "(\<forall>p. (p = christRecipient createdGrace \<or> p = christRecipient deity) = (p = son)) \<and> createdGrace \<noteq> deity"
    by (rule many_reasons_for_honour_can_terminate_in_exactly_one_person[where recipient=christRecipient and created=createdGrace and uncreated=deity and christ=son, OF human divine different])
  with common three show ?thesis by blast
qed

lemma two_distinct_operations_that_merit_honor_can_belong_to_the_same_person:
  fixes human divine :: "'operation"
    and christ :: "'person"
    and agent :: "'operation \<Rightarrow> 'person"
    and honorable :: "'operation \<Rightarrow> bool"
  assumes two: "human \<noteq> divine"
    and firstDeed: "honorable human"
    and secondDeed: "honorable divine"
    and humanAgent: "agent human = christ"
    and divineAgent: "agent divine = christ"
  shows "((\<exists> a b. a \<noteq> b \<and> honorable a \<and> honorable b \<and> agent a = agent b)) \<and> \<not> ((\<forall> a b. honorable a \<longrightarrow> honorable b \<longrightarrow> agent a = agent b \<longrightarrow> a = b))"
using assms by metis

lemma a_new_personal_reference_can_coexist_with_the_retention_of_every_previous_excellence:
  fixes consideredAlone united :: "'case"
    and word humanSupposit :: "'person"
    and wisdom newGift :: "'ground"
    and excellent :: "'case \<Rightarrow> 'ground \<Rightarrow> bool"
    and recipient :: "'case \<Rightarrow> 'person"
  assumes prior: "excellent consideredAlone wisdom"
    and retained: "(\<forall> g. excellent consideredAlone g \<longrightarrow> excellent united g)"
    and additional: "excellent united newGift"
    and absent: "\<not> excellent consideredAlone newGift"
    and hypothetical: "recipient consideredAlone = humanSupposit"
    and actual: "recipient united = word"
    and distinct: "word \<noteq> humanSupposit"
  shows "excellent united wisdom \<and> ((\<exists> g. excellent united g \<and> \<not> excellent consideredAlone g)) \<and> recipient consideredAlone \<noteq> recipient united \<and> \<not> (((\<forall> g. excellent consideredAlone g \<longrightarrow> excellent united g)) \<longrightarrow> recipient consideredAlone = recipient united)"
using assms by metis

lemma honoring_the_word_in_his_flesh_gives_no_second_recipient_beside_the_trinity:
  fixes father word spirit fleshRule wordRule :: "'person"
    and amongThree :: "'person \<Rightarrow> bool"
  assumes reference: "fleshRule = word"
    and identity: "wordRule = word"
    and trinity: "(\<forall> p. amongThree p \<longleftrightarrow> p = father \<or> p = word \<or> p = spirit)"
  shows "fleshRule = wordRule \<and> amongThree fleshRule \<and> \<not> (fleshRule \<noteq> father \<and> fleshRule \<noteq> word \<and> fleshRule \<noteq> spirit)"
proof -
  have h: "amongThree fleshRule \<and> \<not> (fleshRule \<noteq> father \<and> fleshRule \<noteq> word \<and> fleshRule \<noteq> spirit)"
    by (rule honoring_the_humanity_in_the_hypostasis_of_the_word_introduces_no_fourth_person[where father=father and word=word and spirit=spirit and recipient=fleshRule and amongThree=amongThree, OF reference trinity])
  from h identity reference show ?thesis by simp
qed

lemma honor_directed_through_an_outward_sign_can_reach_a_recipient_of_a_different_kind:
  fixes gesture :: "'act"
    and sign :: "'sign"
    and king :: "'person"
    and through :: "'act \<Rightarrow> 'sign"
    and represents :: "'sign \<Rightarrow> 'person"
    and recipient :: "'act \<Rightarrow> 'person"
    and royal :: "'person \<Rightarrow> bool"
    and intrinsicRoyalty :: "'sign \<Rightarrow> bool"
  assumes visible: "through gesture = sign"
    and reference: "represents sign = king"
    and indirect: "(\<forall> a. recipient a = represents (through a))"
    and kingship: "royal king"
    and cloth: "\<not> intrinsicRoyalty sign"
  shows "recipient gesture = king \<and> royal (recipient gesture) \<and> \<not> ((\<forall> a. royal (recipient a) \<longrightarrow> intrinsicRoyalty (through a)))"
using assms by metis

lemma the_created_character_of_the_ground_leaves_open_who_receives_the_act_of_worship:
  fixes act :: "'act"
    and humanity :: "'ground"
    and word :: "'person"
    and target :: "'act \<Rightarrow> 'person"
    and creator merelyCreated :: "'person \<Rightarrow> bool"
    and created :: "'ground \<Rightarrow> bool"
    and attends :: "'act \<Rightarrow> 'ground \<Rightarrow> bool"
    and charge :: "'act \<Rightarrow> bool"
  assumes union: "target act = word"
    and deity: "creator word"
    and exclusion: "(\<forall> p. creator p \<longrightarrow> \<not> merelyCreated p)"
    and chargeCondition: "(\<forall> a. charge a \<longrightarrow> merelyCreated (target a))"
    and nature: "created humanity"
    and directed: "attends act humanity"
  shows "creator (target act) \<and> \<not> charge act \<and> \<not> ((\<forall> a g. attends a g \<longrightarrow> created g \<longrightarrow> charge a))"
proof -
  have h: "creator (target act) \<and> \<not> charge act" by (rule the_creature_only_objection_depends_on_the_recipient_being_the_created_nature_alone[where target=target and adoration=act and word=word and creator=creator and merelyCreated=merelyCreated and idolatrousOnTheseGrounds=charge, OF union deity exclusion chargeCondition])
  from h nature directed show ?thesis by blast
qed

lemma the_same_subsistent_recipient_can_receive_latria_and_dulia_for_distinct_grounds:
  fixes christ :: "'person"
    and deity humanity :: "'ground"
    and latria dulia :: "'person \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes divine: "latria christ deity"
    and created: "dulia christ humanity"
    and reservation: "\<not> latria christ humanity"
  shows "deity \<noteq> humanity \<and> ((\<exists> p. latria p deity \<and> dulia p humanity)) \<and> \<not> ((\<forall> p g. dulia p g \<longrightarrow> latria p g))"
proof -
  have h: "deity \<noteq> humanity \<and> latria christ deity \<and> dulia christ humanity" by (rule worship_of_the_incarnate_word_can_be_specified_by_its_ground[where deity=deity and humanity=humanity and christ=christ and latria=latria and dulia=dulia, OF divine created reservation])
  from h reservation show ?thesis by blast
qed

lemma considering_the_humanity_in_abstraction_does_not_create_a_second_person_to_receive_hyperdulia:
  fixes human divine :: "'description"
    and word :: "'person"
    and subject :: "'description \<Rightarrow> 'person"
    and created exceptionalVeneration :: "'description \<Rightarrow> bool"
  assumes createdHuman: "created human"
    and uncreated: "\<not> created divine"
    and excellent: "exceptionalVeneration human"
    and one: "subject human = word"
    and other: "subject divine = word"
  shows "human \<noteq> divine \<and> subject human = subject divine \<and> ((\<exists> d. subject d = word \<and> exceptionalVeneration d)) \<and> \<not> ((\<forall> a b. subject a = subject b \<longrightarrow> created a \<longrightarrow> created b))"
using assms by metis

lemma being_less_than_the_father_in_the_human_respect_leaves_the_ground_of_divine_honor_intact:
  fixes human divine :: "'respect"
    and available serves equal latria :: "'respect \<Rightarrow> bool"
  assumes obeys: "serves human"
    and shared: "equal divine"
    and excludes: "(\<forall> r. equal r \<longrightarrow> \<not> serves r)"
    and live: "available divine"
    and ground: "(\<forall> r. equal r \<longrightarrow> latria r)"
    and limit: "(\<forall> r. serves r \<longrightarrow> \<not> latria r)"
  shows "serves human \<and> \<not> ((\<forall> r. available r \<longrightarrow> serves r)) \<and> latria divine \<and> \<not> latria human \<and> human \<noteq> divine"
proof -
  have h: "serves human \<and> \<not> (\<forall>r. available r \<longrightarrow> serves r)"
    by (rule qualifying_service_preserves_divine_equality[where human=human and divine=divine and serves=serves and equal=equal and available=available]; use obeys shared excludes live in blast)
  from h shared ground limit show ?thesis by metis
qed

end
