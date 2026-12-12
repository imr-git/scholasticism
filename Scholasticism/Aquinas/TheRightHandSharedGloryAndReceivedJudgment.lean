import Scholasticism.Aquinas.WorshipAndMediation
import Scholasticism.Lombard.AppropriationArguments
import Scholasticism.Aquinas.CelestialPrecedenceAndTheEntranceOfTheHead

namespace Aquinas.TheRightHandSharedGloryAndReceivedJudgment

/-- III.58.1, arg. 1. The objection combines John 4:24 with a condition on bodily sides. Its conclusion concerns a local right side, and the extension of that conclusion to honor requires a univocal reading. -/
theorem the_incorporeality_of_god_excludes_a_right_side_if_the_term_is_given_its_spatial_sense
    {P : Type}
    (father : P)
    (bodily localRight : P → Prop)
    (john : ¬ bodily father)
    (position : ∀ p, localRight p → bodily p) :
    ¬ localRight father := fun h => john (position _ h)

/-- III.58.1, ad 1. John Damascene restricts local sides to circumscribed subjects. He assigns divine glory and honor to the nonlocal right hand. These two different senses explain how the latter can be affirmed while the former is excluded. -/
theorem damascenes_restriction_of_local_right_to_circumscribed_subjects_leaves_the_predication_of_glory_available
    {P : Type}
    (father : P)
    (circumscribed hasLocalRight glorious : P → Prop)
    (divinity : ¬ circumscribed father)
    (sides : ∀ p, hasLocalRight p → circumscribed p)
    (honor : glorious father) :
    glorious father ∧ ¬ hasLocalRight father := ⟨honor,fun h => divinity (sides _ h)⟩

/-- III.58.1, arg. 2. With bodily right and left taken as converse relations, assigning the right position to the Son yields the left position for the Father. The objection depends on that geometry. -/
theorem the_geometric_reciprocity_of_right_and_left_would_place_the_father_to_the_left_on_a_spatial_reading
    {P : Type}
    (father son : P)
    (right left : P → P → Prop)
    (literal : right son father)
    (converse : ∀ a b, right a b → left b a) :
    left father son := converse _ _ literal

/-- III.58.1, ad 2. Augustine’s catechetical sermon gives happiness and misery as the two terms of the comparison. Where the Father lacks all misery, a beatitude predicated of the Son does not produce any complementary misery in the Father. -/
theorem taking_right_as_beatitude_and_left_as_misery_prevents_the_positional_reciprocity_from_carrying_over
    {P : Type}
    (father son : P)
    (blessed miserable : P → Prop)
    (happy : blessed son)
    (noMisery : ¬ miserable father) :
    ¬ (blessed son → miserable father) := fun transfer => noMisery (transfer happy)

/-- III.58.1, arg. 3. Acts 7 speaks of Stephen seeing the Son of Man standing. If this and the creed used the same literal predicate with incompatible posture, the objection would follow. -/
theorem the_vision_of_christ_standing_would_exclude_sitting_if_both_were_opposed_postures_at_one_time
    {P : Type}
    (christ : P)
    (standing seated : P → Prop)
    (acts : standing christ)
    (opposed : ∀ p, standing p → ¬ seated p) :
    ¬ seated christ := opposed _ acts

/-- III.58.1, ad 3. Gregory explains the standing figure by aid offered to Stephen and the seat by judicial authority in Mark. Help and judgment can be predicated of one subject without asserting two contrary physical positions. -/
theorem the_standing_helper_of_stephen_can_also_be_the_seated_judge
    {P : Type}
    (christ : P)
    (helps judges : P → Prop)
    (stephen : helps christ)
    (mark : judges christ) :
    (∃ p, helps p ∧ judges p) ∧ ¬ (∀ p, helps p → ¬ judges p) := ⟨⟨christ,stephen,mark⟩,fun all => all _ stephen mark⟩

/-- III.58.1, s. c.. Mark 16:19 gives the ascent and sitting at God’s right hand as successive descriptions of the Lord Jesus. It supplies a single personal subject for both. -/
theorem mark_ascribes_ascent_and_session_to_the_same_lord_jesus
    {P : Type}
    (lord : P)
    (ascended sits : P → Prop)
    (mark : ascended lord ∧ sits lord) :
    ∃ p, ascended p ∧ sits p := ⟨lord,mark⟩

/-- III.58.2, arg. 1. The objection takes a name appropriated to the Son and treats the associated metaphor of session as an exclusive personal relation to a distinct bearer of that name. -/
theorem the_title_right_hand_would_exclude_sitting_at_the_right_if_the_two_predicates_were_exclusive
    {P : Type}
    (son : P)
    (namedRight sitsRight : P → Prop)
    (title : namedRight son)
    (exclusive : ∀ p, namedRight p → ¬ sitsRight p) :
    ¬ sitsRight son := exclusive _ title

/-- III.58.2, ad 1. Aquinas distinguishes appropriation as power of the Father from the shared divine glory, beatitude and judgment. A perfection shared with a second person cannot, merely by that sharing, identify the recipient of the appropriated title. -/
theorem a_name_appropriated_to_the_son_can_be_used_alongside_a_perfection_common_to_the_three
    {P : Type}
    (son spirit : P)
    (glorious namedRight : P → Prop)
    (common : glorious spirit)
    (title : namedRight son)
    (particular : ¬ namedRight spirit) :
    namedRight son ∧ ¬ (∀ p, glorious p → namedRight p) := ⟨title,fun all => particular (all _ common)⟩

/-- III.58.2, arg. 2. The human nature is taken up. Transferring the absence of local assumption in divinity to divine session needs the further condition that the two predicates possess exactly the same scope. -/
theorem two_clauses_in_mark_would_exclude_divine_session_if_they_required_the_same_natural_respect
    {R : Type}
    (divine : R)
    (takenUp seated : R → Prop)
    (unchanged : ¬ takenUp divine)
    (transfer : ∀ r, seated r → takenUp r) :
    ¬ seated divine := fun h => unchanged (transfer _ h)

/-- III.58.2, ad 2. Aquinas assigns the human reception of honor to exaltation and the divine possession of honor to eternal origin. A common predicate does not imply a common mode of acquisition. -/
theorem eternal_possession_by_origin_and_the_human_reception_of_honor_are_distinct_grounds_for_attributing_it
    {R : Type}
    (divine human : R)
    (honor assumedInto : R → Prop)
    (divinity : honor divine)
    (eternal : ¬ assumedInto divine)
    (exaltation : assumedInto human) :
    assumedInto human ∧ ¬ (∀ r, honor r → assumedInto r) := ⟨exaltation,fun all => eternal (all _ divinity)⟩

/-- III.58.2, arg. 3. The objection assumes the sentence expresses equality alone. If equality is symmetric and sufficient to license the directional formula, it could be asserted in reverse. -/
theorem a_symmetric_rule_based_solely_on_equality_would_reverse_the_persons_named_in_the_creed
    {P : Type}
    (father son : P)
    (equal sitsWith : P → P → Prop)
    (consubstantial : equal son father)
    (symmetry : ∀ a b, equal a b → equal b a)
    (sufficient : ∀ a b, equal a b → sitsWith a b) :
    sitsWith father son := sufficient _ _ (symmetry _ _ consubstantial)

/-- III.58.2, ad 3. Lombard I.31 and this reply cite Augustine on unity, equality and concord. His account of common perfections and distinct persons yields equality of an essential perfection for Father and Son. The directional origin of the Son, and its absence in reverse, supplies a further condition for this creedal formula. Aquinas allows the Spirit to be named in the relevant sense. -/
theorem the_common_divine_perfections_do_not_reverse_the_order_of_origin_named_in_the_creed
    {P N M : Type}
    (father son spirit : P)
    (nature : P → N)
    (absolute : M → N → Prop)
    (title : P → M)
    (origin : P → P → Prop)
    (mark : M)
    (three : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (shared : nature father = nature son ∧ nature son = nature spirit)
    (proper : title father ≠ title son ∧ title son ≠ title spirit ∧ title father ≠ title spirit)
    (generation : origin son father)
    (direction : ¬ origin father son) :
    (absolute mark (nature son) ↔ absolute mark (nature father)) ∧ origin son father ∧ ¬ origin father son := ⟨(Lombard.shared_essential_perfections_and_exclusive_personal_titles_can_hold_for_all_three_persons father son spirit nature absolute title three shared proper).1 son father mark,generation,direction⟩

/-- III.58.2, s. c.. Damascene associates the right hand with divine glory and honor. His premise that the consubstantial Son possessed it before the ages establishes its independence from the subsequent historical ascent. -/
theorem damascene_attributes_the_divine_glory_to_the_son_before_the_incarnation
    {T : Type}
    (before : T)
    (sonHasGlory incarnate : T → Prop)
    (damascene : sonHasGlory before)
    (earlier : ¬ incarnate before) :
    ¬ (∀ t, sonHasGlory t → incarnate t) := fun all => earlier (all _ damascene)

/-- III.58.3, arg. 1. The objection applies Damascene’s divine honor to the humanity considered in its natural condition. Identifying every meaning of session with essential divine honor would then exclude the human attribution. -/
theorem denying_essential_divine_glory_of_human_nature_excludes_session_only_under_an_essential_glory_reading
    {R : Type}
    (human : R)
    (essentiallyDivine seated : R → Prop)
    (created : ¬ essentiallyDivine human)
    (exclusive : ∀ r, seated r → essentiallyDivine r) :
    ¬ seated human := fun h => created (exclusive _ h)

/-- III.58.3, ad 1. Aquinas follows Damascene in speaking of one hypostasis adored with its flesh. The argument of III.25.1 identifies the one recipient while distinguishing the created and uncreated grounds. The natural conditions of the humanity need no change into deity. -/
theorem one_person_receives_the_honor_of_the_word_in_his_flesh_even_with_distinct_grounds_of_honor
    {P G : Type}
    (christ : P)
    (created uncreated : G)
    (recipient : G → P)
    (human : recipient created = christ)
    (divine : recipient uncreated = christ)
    (difference : created ≠ uncreated) :
    (∀ p, p = recipient created ∨ p = recipient uncreated ↔ p = christ) ∧ created ≠ uncreated := Aquinas.WorshipAndMediation.many_reasons_for_honour_can_terminate_in_exactly_one_person christ created uncreated recipient human divine difference

/-- III.58.3, arg. 2. The objector opposes human subjection in 1 Corinthians 15 to coregency. The inference tacitly restricts coregency to equality in every respect. -/
theorem the_human_subjection_predicated_by_paul_would_exclude_coregency_if_every_coregent_were_unqualifiedly_equal
    {R : Type}
    (human : R)
    (subject coregent : R → Prop)
    (paul : subject human)
    (restriction : ∀ r, coregent r → ¬ subject r) :
    ¬ coregent human := fun h => restriction _ h paul

/-- III.58.3, ad 2. Aquinas restricts the denial of equality to the natural condition of the humanity. The same humanity receives a greater blessedness and judicial authority over creatures. That is enough to defeat exclusivity between subjection and all rule. -/
theorem subjection_in_human_nature_and_judicial_precedence_over_creatures_can_belong_to_the_same_subject
    {R : Type}
    (human : R)
    (subject rulesCreatures : R → Prop)
    (paul : subject human)
    (exaltation : rulesCreatures human) :
    ¬ (∀ r, subject r → ¬ rulesCreatures r) := fun all => all _ paul exaltation

/-- III.58.3, arg. 3. The glosses on Romans and Hebrews associate sitting with equality but also discuss the highest goods of God. The objection uses the first interpretation together with John 14 on the Father’s greatness. -/
theorem a_gloss_equating_session_with_the_father_would_exclude_human_session_under_this_one_interpretation
    {R : Type}
    (human : R)
    (equalToFather sessionAsEquality : R → Prop)
    (john : ¬ equalToFather human)
    (gloss : ∀ r, sessionAsEquality r → equalToFather r) :
    ¬ sessionAsEquality human := fun h => john (gloss _ h)

/-- III.58.3, ad 3. The reply assigns equality to the person assuming, while the human nature can itself have the better divine gifts in comparison with other creatures. The two comparisons have different standards. -/
theorem superiority_to_creatures_does_not_require_equality_of_the_assumed_nature_with_the_father
    {R : Type}
    (human : R)
    (exceedsCreatures equalsFather : R → Prop)
    (grace : exceedsCreatures human)
    (created : ¬ equalsFather human) :
    ¬ (∀ r, exceedsCreatures r → equalsFather r) := fun all => created (all _ grace)

/-- III.58.3, s. c.. The creed sermon cited under Augustine’s name ascribes judgment received and future judgment exercised to one subject. Its positive agency supports interpreting the right hand as judicial power bestowed on the assumed man. -/
theorem the_assumed_man_who_underwent_judgment_is_identified_with_the_one_who_will_judge
    {P : Type}
    (christ : P)
    (wasJudged willJudge : P → Prop)
    (sermon : wasJudged christ ∧ willJudge christ) :
    ∃ p, wasJudged p ∧ willJudge p := ⟨christ,sermon⟩

/-- III.58.4, arg. 1. Ephesians 2 attributes being seated in the heavens to the members in Christ. The objection takes corporate attribution as a direct individual holding of the prerogative. -/
theorem ephesians_would_distribute_the_prerogative_to_all_members_if_being_seated_in_christ_meant_holding_his_individual_office
    {P : Type}
    (disciple : P)
    (inHead personalSeat : P → Prop)
    (ephesians : inHead disciple)
    (transfer : ∀ p, inHead p → personalSeat p) :
    personalSeat disciple := transfer _ ephesians

/-- III.58.4, ad 1. The reply coordinates Ephesians 2 with Romans 8. The head has already risen, while the member’s individual bodily resurrection is still awaited. This case defeats the unrestricted transfer from participation in the head to present individual possession. -/
theorem an_event_already_accomplished_in_the_head_can_still_be_future_in_his_members
    {P : Type}
    (head member : P)
    (risenInSelf countsInHead : P → Prop)
    (christ : risenInSelf head)
    (ephesians : countsInHead member)
    (romans : ¬ risenInSelf member) :
    risenInSelf head ∧ ¬ (∀ p, countsInHead p → risenInSelf p) := ⟨christ,fun all => romans (all _ ephesians)⟩

/-- III.58.4, arg. 2. The objection treats Augustine’s explanation as exhaustively identifying session with dwelling in beatitude. On that restriction it would apply to a further blessed person. -/
theorem if_session_meant_only_being_blessed_it_would_extend_to_other_blessed_persons
    {P : Type}
    (saint : P)
    (blessed sits : P → Prop)
    (gift : blessed saint)
    (exhaustive : ∀ p, blessed p → sits p) :
    sits saint := exhaustive _ gift

/-- III.58.4, ad 2. In Matthew 25 the sheep are placed on the right. Aquinas nevertheless distinguishes derivative blessedness from holding it with the proper dominion of Christ. Applying the article’s unique-prerogative rule gives a blessed person lacking this prerogative. -/
theorem sharing_beatitude_does_not_entail_having_it_with_christs_proper_dominion
    {P : Type}
    (christ saint : P)
    (properSeat blessed : P → Prop)
    (sole : ∀ p, properSeat p → p = christ)
    (other : saint ≠ christ)
    (gift : blessed saint) :
    blessed saint ∧ ¬ properSeat saint := ⟨gift,Aquinas.Tertia.a_unique_personal_prerogative_cannot_be_distributed_to_every_blessed_creature P christ saint properSeat sole other⟩

/-- III.58.4, arg. 3. Revelation 3 promises to the victor a seat with Christ, who sat with his Father. Transitivity would transfer the relation straight from the victor to the Father. The reply distinguishes the source of authority. -/
theorem sharing_christs_throne_would_mean_sharing_the_fathers_throne_if_the_two_relations_were_transitive
    {P : Type}
    (victor christ father : P)
    (sitsWith : P → P → Prop)
    (promise : sitsWith victor christ)
    (exalted : sitsWith christ father)
    (transitive : ∀ a b c, sitsWith a b → sitsWith b c → sitsWith a c) :
    sitsWith victor father := transitive _ _ _ promise exalted

/-- III.58.4, ad 3. Aquinas compares Revelation 3 and Matthew 19. The saints can exercise delegated judgment, while Christ is the immediate source of their authority. A chain of reception preserves the distinction of immediate giver. -/
theorem the_saints_receiving_judgment_from_christ_and_christ_receiving_it_from_the_father_differ_in_immediate_source
    {P : Type}
    (father christ saint : P)
    (fromWhom : P → P)
    (first : fromWhom christ = father)
    (second : fromWhom saint = christ)
    (persons : christ ≠ father) :
    fromWhom (fromWhom saint) = father ∧ fromWhom saint ≠ father := ⟨(congrArg fromWhom second).trans first,fun same => persons (second.symm.trans same)⟩

/-- III.58.4, arg. 4. Matthew 20 concerns a place sought at Christ’s side. The objection treats it as the right hand of the Father and assumes someone has been appointed to it. -/
theorem a_prepared_place_at_christs_side_would_extend_the_unique_prerogative_if_the_requested_and_creedal_seats_were_identified
    {P : Type}
    (appointed : P)
    (byChrist properSeat : P → Prop)
    (reading : byChrist appointed)
    (identification : ∀ p, byChrist p → properSeat p) :
    ∃ p, properSeat p := ⟨appointed,identification _ reading⟩

/-- III.58.4, ad 4. Aquinas gives Chrysostom’s reading of a reply accommodated to the petition and offers another reading concerning excellence in shared judicial power. The sons’ request concerns their rank in relation to Christ. Participation in that authority can coexist with the absence of the proper seat. -/
theorem a_request_for_precedence_among_christs_followers_does_not_require_a_claim_to_the_fathers_unique_right_hand
    {P : Type}
    (son : P)
    (sharesJudgment properSeat : P → Prop)
    (delegation : sharesJudgment son)
    (uniqueness : ¬ properSeat son) :
    ¬ (∀ p, sharesJudgment p → properSeat p) := fun all => uniqueness (all _ delegation)

/-- III.58.4, s. c.. Hebrews 1:13 frames the invitation as a rhetorical question about angels. On its exclusive reading an angel really is an instance of an exalted creature to whom this invitation was not addressed. -/
theorem hebrews_denies_the_angels_the_invitation_it_reserves_for_the_son
    {P : Type}
    (angel : P)
    (angelic invited : P → Prop)
    (creature : angelic angel)
    (hebrews : ∀ p, angelic p → ¬ invited p) :
    ∃ p, angelic p ∧ ¬ invited p := ⟨angel,creature,hebrews _ creature⟩

end Aquinas.TheRightHandSharedGloryAndReceivedJudgment
