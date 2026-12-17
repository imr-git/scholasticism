import Scholasticism.Lombard.VisibleMissionArguments
namespace Lombard

/-- I.17.1 §§2–4. Make both the reflexive-love premise and Lombard’s identification explicit. -/
theorem loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading {Person Object : Type}
    (lover : Person)
    (neighbor charity god : Object)
    (loves : Person → Object → Prop)
    (neighborLove : loves lover neighbor)
    (reflects : ∀ p, loves p neighbor → loves p charity)
    (identification : charity = god) :
    loves lover god := by
  exact identification ▸ reflects lover neighborLove

/-- I.17.4 §2. The indispensable gift is distinguished from other gifts. -/
theorem a_gift_without_charity_lacks_the_specified_unitive_effect {Recipient : Type}
    (p : Recipient)
    (otherGifts charity united : Recipient → Prop)
    (gifts : otherGifts p)
    (absence : ¬ charity p)
    (necessity : ∀ q, united q → charity q) :
    otherGifts p ∧ ¬ united p := by
  exact ⟨gifts, fun h => absence (necessity p h)⟩

/-- I.17.5 §§2–4. A creature can lack charity while depending on God’s presence. -/
theorem universal_presence_need_not_include_sanctifying_possession {Person : Type}
    (recipient : Person)
    (present possesses lovesGod : Person → Prop)
    (everywhere : present recipient)
    (absence : ¬ lovesGod recipient)
    (possession : ∀ p, possesses p → lovesGod p) :
    ∃ p, present p ∧ ¬ possesses p := by
  exact ⟨recipient, everywhere, fun h => absence (possession recipient h)⟩

/-- I.17.5 §6. The gloss reads the double portion as two gifts already exercised by Elijah. -/
theorem two_graces_can_be_requested_without_exceeding_the_master_in_either {Gift : Type}
    (prophecy miracles : Gift)
    (masterHas requested : Gift → Prop)
    (distinct : prophecy ≠ miracles)
    (one : requested prophecy ∧ masterHas prophecy)
    (two : requested miracles ∧ masterHas miracles) :
    ∃ g h, g ≠ h ∧ (requested g ∧ masterHas g) ∧ (requested h ∧ masterHas h) := by
  exact ⟨prophecy, miracles, distinct, one, two⟩

/-- I.17.6 §§2–4. Two different grounds for a designation can pick out one referent. -/
theorem two_reasons_for_naming_charity_do_not_require_two_charities {Ground Charity : Type}
    (godLoves makesUsLove : Ground)
    (one : Charity)
    (denotes : Ground → Charity)
    (grounds : godLoves ≠ makesUsLove)
    (first : denotes godLoves = one)
    (second : denotes makesUsLove = one) :
    ¬ (∀ a b, denotes a = denotes b → a = b) := by
  intro identifies
  exact grounds (identifies godLoves makesUsLove (first.trans second.symm))

/-- I.17.6 §5. Distinguish the temporal being-given from the eternal from. -/
theorem temporal_self_giving_does_not_imply_self_origin {Person : Type}
    (spirit : Person)
    (givesToUs originatesFrom : Person → Person → Prop)
    (gift : givesToUs spirit spirit)
    (irreflexive : ∀ p, ¬ originatesFrom p p) :
    ¬ (∀ p q, givesToUs p q → originatesFrom p q) := by
  intro move
  exact irreflexive spirit (move spirit spirit gift)

/-- I.17.6 §§6–7. A mental movement changes, while its source can be unchanged. -/
theorem causing_an_act_does_not_make_the_cause_the_mutable_act {Being : Type}
    (spirit act : Being)
    (changes : Being → Prop)
    (causes : Being → Being → Prop)
    (mover : causes spirit act)
    (movement : changes act)
    (divine : ¬ changes spirit) :
    causes spirit act ∧ spirit ≠ act := by
  refine ⟨mover, ?_⟩
  intro same
  exact divine (same.symm ▸ movement)

/-- I.17.6 §8. Lombard distinguishes acts of faith and love by an intervening virtue. -/
theorem common_divine_agency_need_not_give_the_same_mediation {Act : Type}
    (believing loving : Act)
    (spiritEffects mediated : Act → Prop)
    (faith : spiritEffects believing ∧ mediated believing)
    (charity : spiritEffects loving ∧ ¬ mediated loving) :
    (∃ a, spiritEffects a ∧ mediated a) ∧ (∃ a, spiritEffects a ∧ ¬ mediated a) := by
  exact ⟨⟨believing, faith⟩, ⟨loving, charity⟩⟩

/-- I.17 c.6, SCTA pll1d17c6-d1e3571. Lombard expressly reuses the temporal self-giving established in I.15 c.1 while denying self-origin. -/
theorem the_common_operation_yields_self_giving_without_making_the_spirit_his_own_source {Person Work : Type}
    (father son spirit : Person)
    (giving : Work)
    (performs : Person → Work → Prop)
    (givenByWork : Work → Person)
    (originatesFrom : Person → Person → Prop)
    (sharedAct : performs father giving ∧ performs son giving)
    (common : ∀ w, performs father w → performs son w → performs spirit w)
    (recipient : givenByWork giving = spirit)
    (irreflexive : ∀ p, ¬ originatesFrom p p) :
    (∃ w, performs spirit w ∧ givenByWork w = spirit) ∧ ¬ originatesFrom spirit spirit := by
  have gift := the_spirits_self_giving_follows_from_the_common_external_operation father son spirit giving performs givenByWork sharedAct common recipient
  exact ⟨gift, irreflexive spirit⟩

/-- I.17 c.2 and c.6 §9, SCTA pll1d17c2-d1e3480, pll1d17c2-d1e3564, pll1d17c6-d1e3674. The superlative argument needs a condition excluding distinct unsurpassed gifts. -/
theorem two_unsurpassed_gifts_are_identical_if_distinct_gifts_admit_strict_comparison {Gift : Type}
    (charity spirit : Gift)
    (greater : Gift → Gift → Prop)
    (first : ∀ g, ¬ greater g charity)
    (second : ∀ g, ¬ greater g spirit) :
    charity = spirit ↔ (charity ≠ spirit → greater charity spirit ∨ greater spirit charity) := by
  constructor
  · intro eq ne
    exact False.elim (ne eq)
  · intro comparison
    apply Classical.byContradiction
    intro ne
    obtain champ | champ := comparison ne
    · exact second charity champ
    · exact first spirit champ

/-- I.17 c.2, SCTA pll1d17c2-d1e3537, pll1d17c2-d1e3564. John locates mutual indwelling in the given Spirit, and Augustine ascribes it to charity. -/
theorem identifying_the_gift_by_indwelling_requires_a_distinguishing_effect {Gift Effect : Type}
    (spirit charity : Gift)
    (mutualIndwelling : Effect)
    (effects : Gift → Effect → Prop)
    (spiritual : effects spirit mutualIndwelling)
    (charitable : effects charity mutualIndwelling)
    (properGift : ∀ x, effects x mutualIndwelling → x = spirit) :
    charity = spirit ∧ (∀ x, effects x mutualIndwelling ↔ x = charity) := by
  have same := properGift charity charitable
  refine ⟨same, fun x => ⟨fun hx => (properGift x hx).trans same.symm, ?_⟩⟩
  intro equal
  simpa only [equal, same] using spiritual

/-- I.17 c.3, SCTA pll1d17c3-d1e3477. Augustine contrasts the possessive address in the Psalms with the direct predication in 1 John and John 4. -/
theorem the_psalms_possessive_naming_does_not_by_itself_supply_the_sense_of_johns_predication {Text Form : Type}
    (patience hope charity spirit : Text)
    (form : Text → Form)
    (merelyCausal direct : Text → Prop)
    (psalm : merelyCausal patience)
    (parallel : form hope = form patience)
    (gospel : direct spirit)
    (parallelJohn : form charity = form spirit)
    (contrast : form spirit ≠ form patience)
    (likeLanguage : ∀ x y, form x = form y → (merelyCausal y → merelyCausal x) ∧ (direct y → direct x))
    (exclusive : ∀ x, direct x → ¬ merelyCausal x) :
    merelyCausal hope ∧ direct charity ∧ ¬ merelyCausal charity ∧ form charity ≠ form hope := by
  have interpretation := (likeLanguage charity spirit parallelJohn).2 gospel
  refine ⟨(likeLanguage hope patience parallel).1 psalm, interpretation, exclusive charity interpretation, ?_⟩
  intro same
  exact contrast (parallelJohn.symm.trans (same.trans parallel))

/-- I.17 c.1 §4, SCTA pll1d17c1-d1e3564, pll1d17c1-d1e3618. The negative conclusion follows through the intermediate condition of abiding in charity. -/
theorem absence_of_fraternal_love_excludes_abiding_under_the_johannine_interpretation {Person : Type}
    (lovesBrother inCharity inGod : Person → Prop)
    (fraternal : ∀ p, inCharity p → lovesBrother p)
    (abiding : ∀ p, inGod p → inCharity p) :
    ∀ p, ¬ lovesBrother p → ¬ inCharity p ∧ ¬ inGod p := by
  intro p absent
  have outside : ¬ inCharity p := fun h => absent (fraternal p h)
  exact ⟨outside, fun h => outside (abiding p h)⟩

/-- I.17 c.1 §3, SCTA pll1d17c1-d1e3525. Augustine compares the inwardly present love with the brother who is its object. -/
theorem the_inward_love_can_be_better_known_than_the_brother_on_lombards_identification {Object : Type}
    (brother charity god : Object)
    (moreCertain : Object → Object → Prop)
    (inward : moreCertain charity brother)
    (identification : charity = god)
    (strict : ∀ x, ¬ moreCertain x x) :
    moreCertain god brother ∧ god ≠ brother := by
  have knowledge : moreCertain god brother := identification ▸ inward
  refine ⟨knowledge, ?_⟩
  intro same
  exact strict brother (same ▸ knowledge)

/-- I.17 c.6 §9, SCTA pll1d17c6-d1e3674, pll1d17c6-d1e3694. Augustine distinguishes the gift distributed in its effects from the undivided giver received by all. -/
theorem different_shares_of_created_gifts_can_accompany_one_personal_gift {Recipient Gift : Type}
    (first second : Recipient)
    (spirit : Gift)
    (personal : Recipient → Gift)
    (share : Recipient → Nat)
    (one : personal first = spirit)
    (other : personal second = spirit)
    (measure : share first ≠ share second) :
    first ≠ second ∧ personal first = personal second ∧ ¬ (∀ x y, personal x = personal y → share x = share y) := by
  have same := one.trans other.symm
  refine ⟨?_, same, fun uniform => measure (uniform first second same)⟩
  intro equal
  exact measure (congrArg share equal)

/-- I.17 c.4 §3. Lombard identifies reception of the Spirit in the proper sense through the Spirit’s efficacious production of love, and recalls the preceding contrast with other gifts. SCTA pll1d17c4-d1e3503. -/
theorem the_spirits_effective_gift_of_charity_distinguishes_proper_possession_from_the_presence_of_other_gifts {Person : Type}
    (recipient gifted : Person)
    (gifts charity united proper lovesGod lovesNeighbor : Person → Prop)
    (effective : charity recipient)
    (fruits : ∀ p, charity p → lovesGod p ∧ lovesNeighbor p)
    (having : ∀ p, proper p ↔ charity p)
    (otherGifts : gifts gifted)
    (absent : ¬ charity gifted)
    (unionRule : ∀ p, united p → charity p) :
    (proper recipient ∧ lovesGod recipient ∧ lovesNeighbor recipient) ∧ (gifts gifted ∧ ¬ united gifted ∧ ¬ proper gifted) ∧ recipient ≠ gifted := by
  have first := (having recipient).2 effective
  have love := fruits recipient effective
  obtain ⟨other, noUnion⟩ := a_gift_without_charity_lacks_the_specified_unitive_effect gifted gifts charity united otherGifts absent unionRule
  exact ⟨⟨first, love⟩, ⟨other, noUnion, fun h => absent ((having gifted).1 h)⟩, fun same => absent (same ▸ effective)⟩

/-- I.17. The argument joins the personal identity of the gift, the effect of charity, and the reflexive love of the charity by which one loves a neighbor. SCTA pll1d17c1-d1e3480. -/
theorem the_charity_that_moves_a_person_to_love_is_on_lombards_reading_a_divine_object_of_reflexive_love {Gift Recipient : Type}
    (charity spirit : Gift)
    (lover : Recipient)
    (giftOfAbiding divine : Gift → Prop)
    (movesToLove isSent lovesGift : Recipient → Gift → Prop)
    (loveWitness : giftOfAbiding charity)
    (spiritWitness : giftOfAbiding spirit)
    (oneGift : ∀ x y, giftOfAbiding x → giftOfAbiding y → x = y)
    (godhead : divine spirit)
    (fruit : movesToLove lover charity)
    (mission : ∀ p g, movesToLove p g → isSent p g)
    (reflection : lovesGift lover charity) :
    isSent lover spirit ∧ lovesGift lover spirit ∧ (∃ g, divine g ∧ isSent lover g ∧ lovesGift lover g) := by
  have identity := johns_identification_of_the_one_gift_connects_love_and_spirit charity spirit giftOfAbiding loveWitness spiritWitness oneGift
  have sent : isSent lover spirit := identity ▸ mission lover charity fruit
  have beloved : lovesGift lover spirit := identity ▸ reflection
  exact ⟨sent, beloved, spirit, godhead, sent, beloved⟩

/-- I.17. The opening sentence carries forward I.15 c.1 on the Spirit given by the Father, Son and himself. Lombard next explains the new gift through the recipient’s love. The temporal giving can begin in one already reached by divine omnipresence. SCTA pll1d17c1-d1e3477. -/
theorem the_spirit_who_is_temporally_given_by_all_three_can_be_received_as_a_new_gift_where_he_was_already_present {Person Work Recipient Stage : Type}
    (father son spirit : Person)
    (giving : Work)
    (receiver : Recipient)
    (before after : Stage)
    (performs : Person → Work → Prop)
    (giftOf : Work → Person)
    (present localArrival : Recipient → Prop)
    (madeLover received : Recipient → Stage → Prop)
    (shared : performs father giving ∧ performs son giving)
    (common : ∀ w, performs father w → performs son w → performs spirit w)
    (given : giftOf giving = spirit)
    (everywhere : ∀ x, present x)
    (arrival : ∀ x, localArrival x → ¬ present x)
    (formerly : ¬ madeLover receiver before)
    (now : madeLover receiver after)
    (meaning : ∀ x t, received x t ↔ madeLover x t) :
    (∃ w, performs spirit w ∧ giftOf w = spirit) ∧ (present receiver ∧ ¬ localArrival receiver) ∧ (¬ received receiver before ∧ received receiver after) ∧ before ≠ after := by
  have hisGift := the_spirits_self_giving_follows_from_the_common_external_operation father son spirit giving performs giftOf shared common given
  have noTravel := an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place receiver present localArrival everywhere arrival
  exact ⟨hisGift,⟨everywhere receiver,noTravel⟩,⟨fun h => formerly ((meaning receiver before).1 h),(meaning receiver after).2 now⟩,fun same => formerly (same ▸ now)⟩

/-- I.17. Both sides distinguish God loving us and our loving God. If every love-principle determined a unique ordered pair of lover and beloved, opposite directions for distinct lovers would entail different principles. Lombard declines this additional condition. SCTA pll1d17c6-d1e3477. -/
theorem a_difference_of_direction_between_the_two_acts_of_love_does_not_alone_determine_whether_their_principle_is_one {Person Principle Act : Type}
    (god human : Person)
    (divineLove humanLove : Act)
    (agent beloved : Act → Person)
    (ground : Act → Principle)
    (distinct : god ≠ human)
    (outward : agent divineLove = god ∧ beloved divineLove = human)
    (returning : agent humanLove = human ∧ beloved humanLove = god) :
    divineLove ≠ humanLove ∧ ((∀ a b, ground a = ground b → agent a = agent b ∧ beloved a = beloved b) → ground divineLove ≠ ground humanLove) ∧ (ground divineLove = ground humanLove → ¬ (∀ a b, ground a = ground b → beloved a = beloved b)) := by
  have differentActs : divineLove ≠ humanLove := fun same => distinct (outward.1.symm.trans ((congrArg agent same).trans returning.1))
  refine ⟨differentActs,?_,?_⟩
  · intro determined one
    exact distinct (outward.1.symm.trans (((determined divineLove humanLove one).1).trans returning.1))
  · intro one determinesTarget
    exact distinct (returning.2.symm.trans ((determinesTarget divineLove humanLove one).symm.trans outward.2))

/-- I.17. The part of Augustine’s definition quoted in the Summa names enjoyment of God for his own sake. Lombard also quotes the orientation of self and neighbor toward God. The mind’s mutable act in these respects is distinguishable from the uncreated mover. SCTA pll1d17c6-d1e3578. -/
theorem the_movement_toward_god_and_the_neighbor_is_created_without_identifying_its_divine_mover_with_that_movement {Being Person : Type}
    (spirit act : Being)
    (god neighbor : Person)
    (changes created : Being → Prop)
    (causes : Being → Being → Prop)
    (lovesFor : Being → Person → Person → Prop)
    (move : causes spirit act)
    (inTime : changes act)
    (unchanging : ¬ changes spirit)
    (creaturely : ∀ x, changes x → created x)
    (divine : ¬ created spirit)
    (enjoys : lovesFor act god god)
    (forGod : lovesFor act neighbor god) :
    (created act ∧ ¬ created spirit ∧ spirit ≠ act) ∧ (lovesFor act god god ∧ lovesFor act neighbor god) ∧ ¬ (∀ x y, causes x y → created y → created x) := by
  have distinction := causing_an_act_does_not_make_the_cause_the_mutable_act spirit act changes causes move inTime unchanging
  have made := creaturely act inTime
  exact ⟨⟨made,divine,distinction.2⟩,⟨enjoys,forGod⟩,fun transfer => divine (transfer spirit act distinction.1 made)⟩

/-- I.17. Lombard supposes the Spirit works all three acts and specifies an intervening virtue for faith and hope, and none for love. Thus all three remain effects of one agent although love falls outside the class of acts worked through an intervening virtue. SCTA pll1d17c6-d1e3670. -/
theorem the_masters_examples_of_faith_and_hope_locate_the_dispute_about_charity_in_the_intervening_virtue {Act Virtue : Type}
    (belief hope love : Act)
    (faithVirtue hopeVirtue : Virtue)
    (worked : Act → Prop)
    (through : Act → Virtue → Prop)
    (beliefWorked : worked belief)
    (hopeWorked : worked hope)
    (loveWorked : worked love)
    (faith : through belief faithVirtue)
    (expectation : through hope hopeVirtue)
    (immediate : ∀ h, ¬ through love h) :
    (worked belief ∧ worked hope ∧ worked love) ∧ (belief ≠ love ∧ hope ≠ love) ∧ (∃ a, worked a ∧ ∃ h, through a h) ∧ (∃ a, worked a ∧ ¬ (∃ h, through a h)) := by
  have noHabit : ¬ (∃ h, through love h) := fun ⟨h, path⟩ => immediate h path
  have modes := common_divine_agency_need_not_give_the_same_mediation belief love worked (fun a => ∃ h, through a h) ⟨beliefWorked,faithVirtue,faith⟩ ⟨loveWorked,noHabit⟩
  exact ⟨⟨beliefWorked,hopeWorked,loveWorked⟩,⟨fun eq => immediate faithVirtue (eq ▸ faith),fun eq => immediate hopeVirtue (eq ▸ expectation)⟩,modes⟩

/-- I.17. Augustine XV.18.32 gives the converse case in detail. Someone unable to give possessions or lacking an occasion of martyrdom can possess the charity which leads to the kingdom. Lombard condenses the conditions after the list from 1 Corinthians 13. SCTA pll1d17c4-d1e3503. -/
theorem the_absence_of_possessions_to_distribute_or_of_an_occasion_for_martyrdom_does_not_bar_the_end_ascribed_to_charity {Person : Type}
    (gifted poor : Person)
    (gifts charity kingdom means distributes trial martyrdom : Person → Prop)
    (otherGifts : gifts gifted)
    (withoutLove : ¬ charity gifted)
    (needed : ∀ p, kingdom p → charity p)
    (love : charity poor)
    (leads : ∀ p, charity p → kingdom p)
    (noProperty : ¬ means poor)
    (giving : ∀ p, distributes p → means p)
    (noOccasion : ¬ trial poor)
    (dying : ∀ p, martyrdom p → trial p) :
    (gifts gifted ∧ ¬ kingdom gifted) ∧ (kingdom poor ∧ ¬ distributes poor ∧ ¬ martyrdom poor) ∧ poor ≠ gifted ∧ ¬ (∀ p, kingdom p → distributes p ∨ martyrdom p) := by
  have first := a_gift_without_charity_lacks_the_specified_unitive_effect gifted gifts charity kingdom otherGifts withoutLove needed
  have arrives := leads poor love
  have noAlms : ¬ distributes poor := fun h => noProperty (giving poor h)
  have noMartyrdom : ¬ martyrdom poor := fun h => noOccasion (dying poor h)
  exact ⟨first,⟨arrives,noAlms,noMartyrdom⟩,(fun same => withoutLove (same ▸ love)),fun rule => (rule poor arrives).elim noAlms noMartyrdom⟩

/-- I.17. Augustine distinguishes faith working through love in Galatians 5:6 from the believing and trembling in James 2:19. The longer comparison follows the affirmative line which Lombard retains. The counterexample concerns saving efficacy, not the nonexistence of faith. SCTA pll1d17c4-d1e3503. -/
theorem two_believers_can_share_assent_without_sharing_the_salutary_use_given_by_charity {Believer : Type}
    (loving trembling : Believer)
    (assents charity worksThroughLove avails : Believer → Prop)
    (first : assents loving ∧ charity loving)
    (other : assents trembling ∧ ¬ charity trembling)
    (active : ∀ p, assents p → charity p → worksThroughLove p)
    (benefit : ∀ p, worksThroughLove p → avails p)
    (necessary : ∀ p, avails p → charity p) :
    (assents loving ∧ assents trembling) ∧ (worksThroughLove loving ∧ avails loving ∧ ¬ avails trembling ∧ ¬ worksThroughLove trembling) ∧ ¬ (∀ p, assents p → avails p) := by
  have good := active loving first.1 first.2
  have second := a_gift_without_charity_lacks_the_specified_unitive_effect trembling assents charity avails other.1 other.2 necessary
  exact ⟨⟨first.1,second.1⟩,⟨good,benefit loving good,second.2,fun h => second.2 (benefit trembling h)⟩,fun rule => second.2 (rule trembling second.1)⟩

/-- I.17. Augustine’s text distinguishes the Spirit as personal love, the charity poured into our hearts and the indwelling of the Trinity. Quaracchi I p.110 §149 and the digital Sentences editions have Deus caritas where the independent Augustinian text has Dei caritas. The personal designation and the subjects of indwelling remain distinct in both. SCTA pll1d17c4-d1e3503. -/
theorem the_proper_name_of_the_personal_gift_and_the_indwelling_of_the_whole_trinity_have_different_extensions {Divine Recipient : Type}
    (father son spirit : Divine)
    (person : Recipient)
    (given : Divine → Recipient → Prop)
    (charity : Recipient → Prop)
    (dwells : Divine → Recipient → Prop)
    (properName : Divine → Prop)
    (gift : given spirit person)
    (effect : ∀ r, given spirit r → charity r)
    (indwelling : ∀ r, charity r → dwells father r ∧ dwells son r ∧ dwells spirit r)
    (proper : ∀ p, properName p ↔ p = spirit)
    (distinction : father ≠ spirit ∧ son ≠ spirit) :
    (charity person ∧ dwells father person ∧ dwells son person ∧ dwells spirit person) ∧ (properName spirit ∧ ¬ properName father ∧ ¬ properName son) ∧ ¬ (∀ p, dwells p person → properName p) := by
  have love := effect person gift
  obtain ⟨pater,filius,donum⟩ := indwelling person love
  have fatherNot : ¬ properName father := fun h => distinction.1 ((proper father).1 h)
  have sonNot : ¬ properName son := fun h => distinction.2 ((proper son).1 h)
  exact ⟨⟨love,pater,filius,donum⟩,⟨(proper spirit).2 rfl,fatherNot,sonNot⟩,fun all => fatherNot (all father pater)⟩

/-- I.17. Whom does the bond of holiness unite?. SCTA pll1d17c1-d1e3525. -/
theorem augustines_bond_of_holiness_unites_angel_and_human_servant_to_each_other_and_subordinates_both_to_charity {Person : Type}
    (angel servant : Person)
    (goodAngel serves bonded subjectToLove : Person → Prop)
    (joined : Person → Person → Prop)
    (angelic : goodAngel angel)
    (human : serves servant)
    (bond : ∀ x, goodAngel x ∨ serves x → bonded x)
    (union : ∀ x y, bonded x → bonded y → joined x y)
    (order : ∀ x, bonded x → subjectToLove x) :
    joined angel servant ∧ subjectToLove angel ∧ subjectToLove servant := by
  have one := bond angel (Or.inl angelic)
  have two := bond servant (Or.inr human)
  exact ⟨union _ _ one two,order _ one,order _ two⟩

/-- I.17. The absence of stumbling in the argument from First John. SCTA pll1d17c1-d1e3564. -/
theorem johns_promise_about_fraternal_love_reaches_perfection_through_light_and_the_absence_of_stumbling {Person : Type}
    (person : Person)
    (lovesBrother inLight stumbles perfect : Person → Prop)
    (love : lovesBrother person)
    (john : ∀ p, lovesBrother p → inLight p ∧ ¬ stumbles p)
    (perfection : ∀ p, ¬ stumbles p → perfect p) :
    inLight person ∧ perfect person ∧ ¬ stumbles person := by
  obtain ⟨light,noStumble⟩ := john _ love
  exact ⟨light,perfection _ noStumble,noStumble⟩

/-- I.17. The visible brother and the two inseparable commandments. SCTA pll1d17c1-d1e3618. -/
theorem the_two_commands_of_love_are_inseparable_on_augustines_reading_of_the_seen_brother_and_unseen_god {Person Object : Type}
    (person : Person)
    (brother charity god : Object)
    (loves : Person → Object → Prop)
    (reflexiveLove : ∀ p, loves p brother → loves p charity)
    (divine : charity = god)
    (unseen : ∀ p, ¬ loves p brother → ¬ loves p god) :
    loves person brother ↔ loves person god := by
  constructor
  · intro fraternal
    exact loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading person brother charity god loves fraternal reflexiveLove divine
  · intro godward
    exact Classical.byContradiction (fun missing => unseen person missing godward)

/-- I.17. Personal charity and the essential predicate in Augustine. SCTA pll1d17c2-d1e3477. -/
theorem proper_personal_naming_of_the_spirit_is_consistent_with_charity_as_a_common_essential_predicate {Person : Type}
    (father son spirit : Person)
    (essentialLove properLove : Person → Prop)
    (common : essentialLove father ∧ essentialLove son ∧ essentialLove spirit)
    (identity : father ≠ spirit)
    (proper : ∀ p, properLove p ↔ p = spirit) :
    properLove spirit ∧ (essentialLove father ∧ ¬ properLove father) ∧ essentialLove son ∧ ¬ (∀ p, essentialLove p → properLove p) := by
  have excluded := fun h => identity ((proper father).1 h)
  exact ⟨(proper spirit).2 rfl,⟨common.1,excluded⟩,common.2.1,fun transfer => excluded (transfer _ common.1)⟩

/-- I.17. The Son of his love in Colossians. SCTA pll1d17c2-d1e3480. -/
theorem the_spirit_as_proper_love_does_not_become_the_father_of_the_son_in_colossians {Person : Type}
    (son spirit fathersLove : Person)
    (divineLove : Person → Prop)
    (sonOf : Person → Person → Prop)
    (nature : divineLove fathersLove)
    (colossians : sonOf son fathersLove)
    (noPaternity : ¬ sonOf son spirit) :
    fathersLove ≠ spirit ∧ ¬ (∀ p, divineLove p → p = spirit) := by
  have differs : fathersLove ≠ spirit := fun eq => noPaternity (eq ▸ colossians)
  exact ⟨differs,fun exclusive => differs (exclusive _ nature)⟩

/-- I.17. The referents of the two Johannine predications. SCTA pll1d17c2-d1e3480. -/
theorem johns_separate_statements_of_divine_origin_and_divine_predication_concern_one_fraternal_love_on_the_masters_reading {Object : Type}
    (fromClause identityClause : Object)
    (fromGod isGod : Object → Prop)
    (origin : fromGod fromClause)
    (predication : isGod identityClause)
    (coreference : fromClause = identityClause) :
    (fromGod fromClause ∧ isGod fromClause) ∧ ¬ (∀ x, fromGod x → ¬ isGod x) := by
  have divine := coreference.symm ▸ predication
  exact ⟨⟨origin,divine⟩,fun disjoint => disjoint _ origin divine⟩

/-- I.17. The two loves and their source in the invisible giving. SCTA pll1d17c4-d1e3480. -/
theorem the_sanctifying_gift_moves_to_both_objects_of_love_and_so_excludes_a_self_sufficient_source_in_the_recipient {Person : Type}
    (p : Person)
    (given lovesGod lovesNeighbor fromGod selfSufficient : Person → Prop)
    (gift : given p)
    (kindles : ∀ x, given x → lovesGod x ∧ lovesNeighbor x)
    (source : ∀ x, lovesGod x → fromGod x)
    (unaided : ∀ x, selfSufficient x → ¬ fromGod x) :
    lovesGod p ∧ lovesNeighbor p ∧ fromGod p ∧ ¬ selfSufficient p := by
  have both := kindles p gift
  have origin := source _ both.1
  exact ⟨both.1,both.2,origin,fun claim => unaided _ claim origin⟩

/-- I.17. What the mutability objection assumes about measure. SCTA pll1d17c5-d1e3480. -/
theorem increase_of_an_intrinsically_invariable_gift_is_contradictory_only_if_recipient_measure_is_made_an_intrinsic_measure {Stage Gift Measure : Type}
    (early late : Stage)
    (spirit : Gift)
    (gift : Stage → Gift)
    (degree : Stage → Measure)
    (oneGift : ∀ s, gift s = spirit)
    (change : degree early ≠ degree late) :
    gift early = gift late ∧ early ≠ late ∧ ¬ (∀ x y, gift x = gift y → degree x = degree y) := by
  have result := same_charity_unequally_received early late spirit gift degree oneGift change
  exact ⟨result.1,fun eq => change (congrArg degree eq),result.2⟩

/-- I.17. Why a gift can be promised to disciples who already love. SCTA pll1d17c5-d1e3524. -/
theorem a_further_giving_to_one_who_already_loves_explains_why_the_promised_gift_does_not_require_unaided_love_before_it {Stage : Type}
    (now later : Stage)
    (loves hasSpirit : Stage → Prop)
    (measure : Stage → Nat)
    (disciple : loves now)
    (requires : ∀ s, loves s → hasSpirit s)
    (promise : hasSpirit later)
    (increase : measure now < measure later) :
    hasSpirit now ∧ hasSpirit later ∧ now ≠ later ∧ ¬ (loves now ∧ ¬ hasSpirit now) := by
  have prior := requires now disciple
  exact ⟨prior,promise,fun eq => Nat.lt_irrefl _ (eq ▸ increase),fun objection => objection.2 prior⟩

/-- I.17. Two kinds of gift in Elisha’s petition. SCTA pll1d17c5-d1e3560. -/
theorem the_combination_of_two_prophetic_gifts_does_not_establish_a_double_degree_of_either_gift {Gift : Type}
    (prophecy miracles : Gift)
    (master requested : Gift → Prop)
    (intensity : Gift → Nat)
    (distinct : prophecy ≠ miracles)
    (first : requested prophecy ∧ master prophecy)
    (second : requested miracles ∧ master miracles) :
    (∃ g h, g ≠ h ∧ (requested g ∧ master g) ∧ (requested h ∧ master h)) ∧ (∃ disciple : Gift → Nat, (∀ g, disciple g = intensity g) ∧ ¬ (∃ g, requested g ∧ intensity g < disciple g)) := by
  refine ⟨two_graces_can_be_requested_without_exceeding_the_master_in_either prophecy miracles master requested distinct first second,⟨intensity,fun _ => rfl,?_⟩⟩
  rintro ⟨g,_,impossible⟩
  exact Nat.lt_irrefl _ impossible

/-- I.17. The Only-begotten’s natural equality and the grace of union. SCTA pll1d17c5-d1e3584. -/
theorem the_natural_equality_of_the_only_begotten_and_the_gracious_union_of_humanity_distinguish_two_grounds_in_the_unmeasured_recipient {Respect : Type}
    (equality unionWithWord : Respect)
    (byNature byGrace : Respect → Prop)
    (sonship : byNature equality ∧ ¬ byGrace equality)
    (assumption : byGrace unionWithWord ∧ ¬ byNature unionWithWord) :
    equality ≠ unionWithWord ∧ ¬ (∀ x, byNature x → byGrace x) ∧ ¬ (∀ x, byGrace x → byNature x) := by
  exact ⟨fun eq => sonship.2 (eq.symm ▸ assumption.1),fun general => sonship.2 (general _ sonship.1),fun general => assumption.2 (general _ assumption.1)⟩

/-- I.17. Individual measures and the exception for Christ. SCTA pll1d17c5-d1e3584. -/
theorem a_finite_recipient_may_advance_toward_a_proper_measure_without_that_measure_governing_christs_reception {Recipient : Type}
    (believer christ : Recipient)
    (receives bounded : Recipient → Prop)
    (before full : Recipient → Nat)
    (disciple : receives believer ∧ bounded believer)
    (completion : before believer < full believer)
    (mediator : receives christ ∧ ¬ bounded christ) :
    believer ≠ christ ∧ (∃ r, receives r ∧ bounded r ∧ before r < full r) ∧ ¬ (∀ r, receives r → bounded r) := by
  exact ⟨fun eq => mediator.2 (eq ▸ disciple.2),⟨believer,disciple.1,disciple.2,completion⟩,fun rule => mediator.2 (rule _ mediator.1)⟩

/-- I.17. The Father’s sending and our answering love. SCTA pll1d17c6-d1e3511. -/
theorem the_mission_of_the_son_and_the_pouring_of_charity_move_in_different_directions_without_requiring_two_principles_of_love {Person Act Principle : Type}
    (god human : Person)
    (sending response : Act)
    (agent objectOf : Act → Person)
    (principle : Act → Principle)
    (persons : god ≠ human)
    (divine : agent sending = god ∧ objectOf sending = human)
    (humanAct : agent response = human ∧ objectOf response = god)
    (common : principle sending = principle response) :
    sending ≠ response ∧ (agent sending = objectOf response ∧ agent response = objectOf sending) ∧ ¬ (∀ a b, principle a = principle b → a = b) := by
  have different : sending ≠ response := fun eq => persons (divine.1.symm.trans ((congrArg agent eq).trans humanAct.1))
  exact ⟨different,⟨divine.1.trans humanAct.2.symm,humanAct.1.trans divine.2.symm⟩,fun rule => different (rule _ _ common)⟩

/-- I.17. Why faith supplies no universal rule against a giver giving himself. SCTA pll1d17c6-d1e3571. -/
theorem faith_given_by_the_spirit_differs_from_the_giver_whereas_the_personal_gift_is_both_given_and_giving {Being : Type}
    (faith spirit : Being)
    (giver : Being → Prop)
    (gives origin : Being → Being → Prop)
    (faithGift : gives spirit faith ∧ ¬ giver faith)
    (personal : giver spirit ∧ gives spirit spirit)
    (underived : ∀ p, ¬ origin p p) :
    (gives spirit faith ∧ faith ≠ spirit) ∧ ¬ (∀ x, gives spirit x → x ≠ spirit) ∧ ¬ (∀ p q, gives p q → origin p q) := by
  have contrast := temporal_self_giving_does_not_imply_self_origin spirit gives origin personal.2 underived
  exact ⟨⟨faithGift.1,fun eq => faithGift.2 (eq.symm ▸ personal.1)⟩,fun rule => rule _ personal.2 rfl,contrast⟩

/-- I.17. Power and virtuous affection in Augustine’s reading of Romans. SCTA pll1d17c6-d1e3600. -/
theorem a_worldly_power_and_an_upright_disposition_fail_to_separate_from_god_on_different_grounds_in_augustines_reading_of_romans {Reading : Type}
    (r : Reading)
    (worldly otherVirtue ownVirtue overcomes helps joins separates : Reading → Prop)
    (cases : worldly r ∨ otherVirtue r ∨ ownVirtue r)
    (power : worldly r → ¬ overcomes r)
    (prevail : worldly r → separates r → overcomes r)
    (other : otherVirtue r → helps r)
    (own : ownVirtue r → joins r)
    (helpful : helps r → ¬ separates r)
    (uniting : joins r → ¬ separates r) :
    ¬ separates r ∧ (otherVirtue r → helps r) ∧ (ownVirtue r → joins r) := by
  refine ⟨?_,other,own⟩
  rcases cases with w | outside | inside
  · exact fun divides => power w (prevail w divides)
  · exact helpful (other outside)
  · exact uniting (own inside)

/-- I.17. Immobile wisdom reaching from end to end. SCTA pll1d17c6-d1e3633. -/
theorem an_unchanging_wisdom_reaching_every_place_can_be_called_mobile_without_translating_from_one_place_to_another {Place Stage Being : Type}
    (wisdom act : Being)
    (early late : Stage)
    (reaches : Place → Prop)
    (present : Place → Stage → Prop)
    (changes : Being → Prop)
    (causes : Being → Being → Prop)
    (everywhere : ∀ p t, present p t)
    (reach : ∀ p, reaches p)
    (mover : causes wisdom act)
    (motion : changes act)
    (fixed : ¬ changes wisdom) :
    (∀ p, reaches p ∧ present p early ∧ present p late) ∧ ¬ (∃ p, ¬ present p early ∧ present p late) ∧ wisdom ≠ act := by
  have result := causing_an_act_does_not_make_the_cause_the_mutable_act wisdom act changes causes mover motion fixed
  exact ⟨fun p => ⟨reach _,everywhere _ _,everywhere _ _⟩,fun ⟨p,missing,_⟩ => missing (everywhere p early),result.2⟩

/-- I.17. God as supreme good and charity as supreme gift. SCTA pll1d17c6-d1e3674. -/
theorem augustines_inseparability_argument_and_the_masters_identification_of_the_highest_gift_require_different_premises {Gift Person : Type}
    (charity spirit : Gift)
    (person : Person)
    (abides separated : Person → Prop)
    (greater : Gift → Gift → Prop)
    (adherent : abides person)
    (security : ∀ p, abides p → ¬ separated p)
    (loveMax : ∀ g, ¬ greater g charity)
    (spiritMax : ∀ g, ¬ greater g spirit)
    (comparison : charity ≠ spirit → greater charity spirit ∨ greater spirit charity) :
    ¬ separated person ∧ charity = spirit := by
  exact ⟨security _ adherent,(two_unsurpassed_gifts_are_identical_if_distinct_gifts_admit_strict_comparison charity spirit greater loveMax spiritMax).2 comparison⟩

/-- I.17. Pride, fullness of love and fullness of God. SCTA pll1d17c1-d1e3525. -/
theorem healing_from_pride_can_increase_participation_in_charity_while_god_remains_its_object {Stage Object : Type}
    (first second : Stage)
    (charity god : Object)
    (freedom : Stage → Nat)
    (fullness : Stage → Object → Nat)
    (healing : freedom first < freedom second)
    (charitable : ∀ x y, freedom x < freedom y → fullness x charity < fullness y charity)
    (identification : charity = god) :
    fullness first god < fullness second god ∧ first ≠ second := by
  have growth := charitable first second healing
  exact ⟨identification ▸ growth,fun eq => Nat.lt_irrefl _ (eq ▸ healing)⟩

/-- I.17. Birth from God and the test of knowing him. SCTA pll1d17c1-d1e3564. -/
theorem the_johannine_test_of_birth_and_knowledge_uses_the_positive_and_negative_cases_of_fraternal_love {Person : Type}
    (loves knows born : Person → Prop)
    (positive : ∀ p, loves p → born p ∧ knows p)
    (negative : ∀ p, ¬ loves p → ¬ knows p) :
    (∀ p, knows p ↔ loves p) ∧ (∀ p, knows p → born p) := by
  have recognition : ∀ p, knows p → loves p := fun p h => Classical.byContradiction (fun missing => negative p missing h)
  exact ⟨fun p => ⟨recognition p,fun h => (positive p h).2⟩,fun p h => (positive p (recognition p h)).1⟩

/-- I.17. Capacity, exercise and the measure of reception. SCTA pll1d17c5-d1e3524. -/
theorem growth_in_the_ability_and_exercise_of_love_follows_the_greater_reception_without_changing_the_personal_gift {Stage Gift : Type}
    (first second : Stage)
    (spirit : Gift)
    (gift : Stage → Gift)
    (received capacity exercise : Stage → Nat)
    (oneGift : ∀ s, gift s = spirit)
    (growth : received first < received second)
    (ability : ∀ x y, received x < received y → capacity x < capacity y)
    (acting : ∀ x y, received x < received y → exercise x < exercise y) :
    (capacity first < capacity second ∧ exercise first < exercise second) ∧ gift first = gift second ∧ ¬ (∀ x y, gift x = gift y → received x = received y) := by
  have uneven := same_charity_unequally_received first second spirit gift received oneGift (Nat.ne_of_lt growth)
  exact ⟨⟨ability _ _ growth,acting _ _ growth⟩,uneven⟩

end Lombard
