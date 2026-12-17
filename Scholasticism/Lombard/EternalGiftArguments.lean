import Scholasticism.Lombard.IndwellingCharityArguments
namespace Lombard

/-- I.18.1. Distinct secondary gifts can be apportioned through one personal Gift. -/
theorem a_shared_personal_gift_need_not_make_individual_allotments_equal {Recipient Gift : Type}
    (first second : Recipient)
    (common : Gift)
    (personalGift allotment : Recipient → Gift)
    (firstGift : personalGift first = common)
    (secondGift : personalGift second = common)
    (different : allotment first ≠ allotment second) :
    ∃ a b, personalGift a = personalGift b ∧ allotment a ≠ allotment b := by
  exact ⟨first, second, firstGift.trans secondGift.symm, different⟩

/-- I.18.2 §7. Son and Spirit can be given, while only one of them is begotten. -/
theorem being_bestowable_does_not_distinguish_the_personal_modes_of_origin {Person : Type}
    (son spirit : Person)
    (bestowable begotten : Person → Prop)
    (sonGift : bestowable son ∧ begotten son)
    (spiritGift : bestowable spirit ∧ ¬ begotten spirit) :
    (∃ p, bestowable p ∧ begotten p) ∧ (∃ p, bestowable p ∧ ¬ begotten p) := by
  exact ⟨⟨son, sonGift⟩, ⟨spirit, spiritGift⟩⟩

/-- I.18.3 §§1–3. Having the nature by birth differs from being personally Son by essence as such. -/
theorem common_divinity_does_not_give_every_bearer_the_name_son {Person : Type}
    (father : Person)
    (hasDivinity isSon : Person → Prop)
    (nature : hasDivinity father)
    (fatherhood : ¬ isSon father) :
    ¬ (∀ p, hasDivinity p → isSon p) := by
  intro identifies
  exact fatherhood (identifies father nature)

/-- I.18.6. The quaestio draws this conditional consequence and postpones its determination. -/
theorem the_deferred_argument_from_self_giving_yields_a_self_relation {Person : Type}
    (spirit : Person)
    (gives relatedToGiver : Person → Person → Prop)
    (selfGift : gives spirit spirit)
    (rule : ∀ giver gift, gives giver gift → relatedToGiver gift giver) :
    relatedToGiver spirit spirit := by
  exact rule spirit spirit selfGift

/-- I.18 c.6, SCTA pll1d18c6-d1e3477. The argument proposed before deferral refers back to the prior result that the Spirit gives himself. This lemma states it conditionally on the proposed relation rule. -/
theorem the_deferred_self_relation_argument_can_recover_its_self_gift_premise_from_common_operation {Person Work : Type}
    (father son spirit : Person)
    (giving : Work)
    (performs : Person → Work → Prop)
    (givenByWork : Work → Person)
    (relatedToGiver : Person → Person → Prop)
    (sharedAct : performs father giving ∧ performs son giving)
    (common : ∀ w, performs father w → performs son w → performs spirit w)
    (recipient : givenByWork giving = spirit)
    (relationRule : ∀ agent w, performs agent w → relatedToGiver (givenByWork w) agent) :
    relatedToGiver spirit spirit := by
  have gift := the_spirits_self_giving_follows_from_the_common_external_operation father son spirit giving performs givenByWork sharedAct common recipient
  obtain ⟨w, acts, who⟩ := gift
  exact who ▸ relationRule spirit w acts

/-- I.18. The personal titles Spirit and gift designate the relation of procession even absent a temporal recipient. SCTA pll1d18c2-d1e3521. -/
theorem eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature {Time Recipient : Type}
    (early : Time)
    (proceeds gift : Time → Prop)
    (given existsAt : Time → Recipient → Prop)
    (origin : ∀ t, proceeds t)
    (personalName : ∀ t, proceeds t → gift t)
    (noRecipient : ∀ p, ¬ existsAt early p)
    (giving : ∀ t p, given t p → existsAt t p) :
    (∀ t, gift t) ∧ (∃ t, gift t ∧ (∀ p, ¬ given t p)) := by
  have designation : ∀ t, gift t := fun t => personalName t (origin t)
  have antecedence := gift_can_precede_any_recipient early gift given existsAt designation noRecipient giving
  exact ⟨designation, antecedence⟩

/-- I.18. The scholastic quotation compresses two arguments in Augustine IV.20.29. The comparison of birth with gift supplies the Father clause. The bodily breathing with Receive the Holy Spirit is then interpreted as a sign of procession also from the Son. SCTA pll1d18c2-d1e3501. -/
theorem the_fathers_procession_clause_and_the_sons_breathing_supply_distinct_premises_for_the_two_source_names_in_the_gift_formula {Person Sign : Type}
    (father son : Person)
    (breathSign : Sign)
    (personalGift : Prop)
    (fromSource : Person → Prop)
    (makes signifies : Person → Sign → Prop)
    (gift : personalGift)
    (firstClause : personalGift → fromSource father)
    (breathing : makes son breathSign)
    (signMeaning : signifies son breathSign)
    (signRule : ∀ p s, makes p s → signifies p s → fromSource p)
    (distinct : son ≠ father) :
    (fromSource father ∧ fromSource son) ∧ ¬ (∀ p, fromSource p → p = father) ∧ (∃ candidate : Person → Prop, candidate father ∧ ¬ candidate son) := by
  have combined := the_sons_breathing_as_a_sign_of_procession_adds_a_premise_to_the_wording_about_the_father father son breathSign fromSource makes signifies (firstClause gift) breathing signMeaning signRule distinct
  exact ⟨combined.1, combined.2, ⟨fun p => p = father, rfl, distinct⟩⟩

/-- I.18. Augustine distinguishes the bodily sign of breathing from the substance of the Spirit and rejects two numerically different Spirits at the Easter giving and the post-Ascension mission. SCTA pll1d18c2-d1e3501. -/
theorem two_occasions_of_giving_the_same_spirit_do_not_make_the_physical_breath_the_personal_gift {Occasion Gift : Type}
    (easter pentecost : Occasion)
    (spirit bodilyBreath : Gift)
    (givenAt : Occasion → Gift)
    (bodily : Gift → Prop)
    (days : easter ≠ pentecost)
    (first : givenAt easter = spirit)
    (second : givenAt pentecost = spirit)
    (corporeal : bodily bodilyBreath)
    (divine : ¬ bodily spirit) :
    (∃ a b, a ≠ b ∧ givenAt a = givenAt b) ∧ bodilyBreath ≠ givenAt easter ∧ ¬ (∀ s t, givenAt s = givenAt t → s = t) := by
  have one := two_givings_of_the_spirit_need_not_be_two_personal_gifts easter pentecost spirit givenAt days first second
  have signApart : bodilyBreath ≠ givenAt easter := by
    intro same
    exact divine ((same.trans first) ▸ corporeal)
  exact ⟨one, signApart, fun injective => days (injective easter pentecost (first.trans second.symm))⟩

/-- I.18. The initial objection moves from the equivalence of giving and donating to the coextension of personal Gift and actually donated. The temporal interval with no creature gives a counterexample to this transition without denying the verbal equivalence. SCTA pll1d18c2-d1e3478. -/
theorem being_the_eternal_personal_gift_does_not_require_being_presently_given_even_when_the_two_verbs_have_the_same_object {Time Recipient : Type}
    (early : Time)
    (proceeds personalGift : Time → Prop)
    (given donated existsAt : Time → Recipient → Prop)
    (origin : ∀ t, proceeds t)
    (nameByOrigin : ∀ t, proceeds t → personalGift t)
    (noCreature : ∀ p, ¬ existsAt early p)
    (reception : ∀ t p, given t p → existsAt t p)
    (synonyms : ∀ t p, given t p ↔ donated t p) :
    (∀ t p, given t p ↔ donated t p) ∧ (∃ t, personalGift t ∧ (∀ p, ¬ donated t p)) ∧ ¬ (∀ t, personalGift t → ∃ p, donated t p) := by
  have time := eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature early proceeds personalGift given existsAt origin nameByOrigin noCreature reception
  obtain ⟨t, named, nobody⟩ := time.2
  have none := fun p h => nobody p ((synonyms t p).2 h)
  refine ⟨synonyms, ⟨t, named, none⟩, ?_⟩
  intro every
  obtain ⟨p, got⟩ := every t named
  exact none p got

/-- I.18. The Son as well as the Spirit can be given to us. With the Son as the begotten and the Spirit not begotten, common bestowability alone cannot determine the proper title. SCTA pll1d18c2-d1e3571. -/
theorem common_bestowability_of_son_and_spirit_cannot_alone_explain_why_gift_is_a_proper_name_of_the_spirit {Person : Type}
    (son spirit : Person)
    (bestowable begotten personalTitle : Person → Prop)
    (first : bestowable son ∧ begotten son)
    (second : bestowable spirit ∧ ¬ begotten spirit)
    (proper : personalTitle spirit)
    (reserved : ¬ personalTitle son) :
    ((∃ p, bestowable p ∧ begotten p) ∧ (∃ p, bestowable p ∧ ¬ begotten p)) ∧ ¬ (∀ p, bestowable p → personalTitle p) ∧ ¬ (∀ p q, (bestowable p ↔ bestowable q) → (personalTitle p ↔ personalTitle q)) := by
  have modes := being_bestowable_does_not_distinguish_the_personal_modes_of_origin son spirit bestowable begotten first second
  have alike : bestowable spirit ↔ bestowable son := ⟨fun _ => first.1, fun _ => second.1⟩
  exact ⟨modes, fun all => reserved (all son first.1), fun rule => reserved ((rule spirit son alike).1 proper)⟩

/-- I.18. Augustine distinguishes what a human being receives in order to exist and the gift received for holiness. First Corinthians 2:11 describes the human spirit in the person. SCTA pll1d18c4-d1e3483. -/
theorem the_two_spirits_called_ours_are_distinguished_by_what_is_received_for_life_and_what_is_received_for_holiness {Gift : Type}
    (natural sanctifying : Gift)
    (received ours forLife forHoliness : Gift → Prop)
    (creation : received natural ∧ forLife natural)
    (grace : received sanctifying ∧ forHoliness sanctifying)
    (distinctEnd : ¬ forLife sanctifying)
    (possessive : ∀ g, received g → ours g) :
    (ours natural ∧ ours sanctifying) ∧ natural ≠ sanctifying ∧ (∃ g, ours g ∧ forHoliness g ∧ ¬ forLife g) ∧ ¬ (∀ g, ours g → forLife g) := by
  have different : natural ≠ sanctifying := fun eq => distinctEnd (eq ▸ creation.2)
  have spiritual := possessive sanctifying grace.1
  exact ⟨⟨possessive natural creation.1,spiritual⟩,different,⟨sanctifying,spiritual,grace.2,distinctEnd⟩,fun rule => distinctEnd (rule sanctifying spiritual)⟩

/-- I.18. Luke 1:17 and Numbers 11:17 are read by Augustine as naming the divine Spirit received by Elijah and Moses. In Numbers 11:25 the Spirit comes also upon the elders. SCTA pll1d18c4-d1e3512. -/
theorem the_spirit_shared_with_the_elders_and_named_after_elijah_cannot_be_identified_with_each_prophets_individual_spirit {Person Spirit : Type}
    (moses elijah elder : Person)
    (gift : Spirit)
    (individual : Person → Spirit)
    (receives calledSpiritOf : Person → Spirit → Prop)
    (mosaic : receives moses gift)
    (prophetic : receives elijah gift)
    (elders : receives elder gift)
    (nameByGift : ∀ p s, receives p s → calledSpiritOf p s)
    (personal : individual moses ≠ individual elijah) :
    (calledSpiritOf moses gift ∧ calledSpiritOf elijah gift ∧ receives elder gift) ∧ ¬ (∀ p s, calledSpiritOf p s → individual p = s) := by
  have first := nameByGift moses gift mosaic
  have second := nameByGift elijah gift prophetic
  exact ⟨⟨first,second,elders⟩,fun reading => personal ((reading moses gift first).trans (reading elijah gift second).symm)⟩

/-- I.18. The Master distinguishes biblical possessives for the given Spirit and the proper name Gift related to Father and Son as eternal source. SCTA pll1d18c5-d1e3480. -/
theorem the_possessive_of_the_spirit_as_received_and_the_name_gift_as_signifying_procession_have_different_termini {Person : Type}
    (father son recipient : Person)
    (source receives eternalTerm temporalTerm : Person → Prop)
    (origins : ∀ p, source p ↔ p = father ∨ p = son)
    (proper : ∀ p, eternalTerm p ↔ source p)
    (bestowal : receives recipient)
    (given : ∀ p, receives p → temporalTerm p)
    (creature : recipient ≠ father ∧ recipient ≠ son) :
    (eternalTerm father ∧ eternalTerm son) ∧ (temporalTerm recipient ∧ ¬ eternalTerm recipient) ∧ ¬ (∀ p, temporalTerm p → eternalTerm p) := by
  have absent : ¬ eternalTerm recipient := by
    intro h
    exact ((origins recipient).1 ((proper recipient).1 h)).elim creature.1 creature.2
  have actual := given recipient bestowal
  exact ⟨⟨(proper father).2 ((origins father).2 (Or.inl rfl)),(proper son).2 ((origins son).2 (Or.inr rfl))⟩,⟨actual,absent⟩,fun all => absent (all recipient actual)⟩

/-- I.18. The Master reads the petition for our bread of the given Son who refreshes us. The personal designation Son still relates to his begetter. SCTA pll1d18c5-d1e3489. -/
theorem the_prayer_for_our_bread_can_name_the_given_son_by_his_benefit_without_referring_his_sonship_to_us {Person : Type}
    (father recipient son : Person)
    (givenTo sonOf nourishes breadFor : Person → Person → Prop)
    (bestowal : givenTo son recipient)
    (creature : recipient ≠ father)
    (birth : ∀ p, sonOf son p → p = father)
    (food : nourishes son recipient)
    (bread : ∀ x y, givenTo x y → nourishes x y → breadFor x y) :
    (givenTo son recipient ∧ breadFor son recipient ∧ ¬ sonOf son recipient) ∧ ¬ (∀ x y, breadFor x y → sonOf x y) := by
  have title := beneficiary_is_not_the_begetter father recipient son givenTo sonOf bestowal creature birth
  have petition := bread son recipient title.1 food
  exact ⟨⟨title.1,petition,title.2⟩,fun rule => title.2 (rule son recipient petition)⟩

/-- I.18. One gift through which other gifts are apportioned. SCTA pll1d18c1-d1e3483. -/
theorem a_different_allotment_to_each_member_can_come_through_the_one_gift_all_members_possess {Person Gift : Type}
    (first second : Person)
    (spirit : Gift)
    (personal portion : Person → Gift)
    (givenThrough : Gift → Gift → Person → Prop)
    (shared : ∀ p, personal p = spirit)
    (different : portion first ≠ portion second)
    (through : ∀ p, givenThrough (personal p) (portion p) p) :
    (∃ a b, personal a = personal b ∧ portion a ≠ portion b) ∧ (∀ p, givenThrough spirit (portion p) p) := by
  have varied := a_shared_personal_gift_need_not_make_individual_allotments_equal first second spirit personal portion (shared _) (shared _) different
  exact ⟨varied,fun p => shared p ▸ through p⟩

/-- I.18. A relation can be present before the title makes it apparent. SCTA pll1d18c2-d1e3521. -/
theorem the_same_relational_referent_can_be_implicit_in_the_name_spirit_and_explicit_in_the_name_gift {Title Relation : Type}
    (spiritName giftName : Title)
    (denotes : Title → Relation)
    (explicitlyRelative : Title → Prop)
    (commonMeaning : denotes spiritName = denotes giftName)
    (names : ¬ explicitlyRelative spiritName ∧ explicitlyRelative giftName) :
    spiritName ≠ giftName ∧ ¬ (∀ x y, denotes x = denotes y → (explicitlyRelative x ↔ explicitlyRelative y)) := by
  exact ⟨fun eq => names.1 (eq.symm ▸ names.2),fun transfer => names.1 ((transfer _ _ commonMeaning).2 names.2)⟩

/-- I.18. An intended giving before an actual recipient exists. SCTA pll1d18c2-d1e3542. -/
theorem two_options_about_having_been_given_before_creatures_are_distinguished_by_future_giving_and_present_reception {Stage Person : Type}
    (early later : Stage)
    (person : Person)
    (proceeds gift : Stage → Prop)
    (given existsAt : Stage → Person → Prop)
    (origin : ∀ t, proceeds t)
    (nameByOrigin : ∀ t, proceeds t → gift t)
    (noCreature : ∀ p, ¬ existsAt early p)
    (receiving : ∀ t p, given t p → existsAt t p)
    (eventual : given later person) :
    (∃ t, gift t ∧ (∀ p, ¬ given t p)) ∧ (given later person ∧ gift later) ∧ early ≠ later := by
  have lasting := eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature early proceeds gift given existsAt origin nameByOrigin noCreature receiving
  have laterLife := receiving _ _ eventual
  exact ⟨lasting.2,⟨eventual,lasting.1 later⟩,fun eq => noCreature person (eq.symm ▸ laterLife)⟩

/-- I.18. The Son given to us and the personal name Gift. SCTA pll1d18c2-d1e3583. -/
theorem being_bestowable_to_us_does_not_make_the_son_a_gift_of_both_persons_in_the_spirits_manner_of_origin {Person : Type}
    (son spirit : Person)
    (bestowable begotten fromBoth properGift : Person → Prop)
    (sonGift : bestowable son ∧ begotten son)
    (spiritGift : bestowable spirit ∧ ¬ begotten spirit)
    (origins : ¬ fromBoth son ∧ fromBoth spirit)
    (criterion : ∀ x, properGift x ↔ fromBoth x ∧ bestowable x) :
    ((∃ x, bestowable x ∧ begotten x) ∧ (∃ x, bestowable x ∧ ¬ begotten x)) ∧ (properGift spirit ∧ ¬ properGift son) ∧ ¬ (∀ x, bestowable x → properGift x) := by
  have contrasted := being_bestowable_does_not_distinguish_the_personal_modes_of_origin son spirit bestowable begotten sonGift spiritGift
  have excluded := fun h => origins.1 (((criterion son).1 h).1)
  exact ⟨contrasted,⟨(criterion spirit).2 ⟨origins.2,spiritGift.1⟩,excluded⟩,fun general => excluded (general _ sonGift.1)⟩

/-- I.18. The prior existence of the giver and the temporal gift. SCTA pll1d18c3-d1e3480. -/
theorem the_spirits_preexisting_substance_refutes_the_claim_that_his_very_being_is_received_only_when_given_to_a_creature {Time Person : Type}
    (prior : Time)
    (spiritExists : Time → Prop)
    (given existsAt : Time → Person → Prop)
    (preexists : spiritExists prior)
    (noneYet : ∀ p, ¬ existsAt prior p)
    (reception : ∀ t p, given t p → existsAt t p) :
    (spiritExists prior ∧ (∀ p, ¬ given prior p)) ∧ ¬ (∀ t, spiritExists t → ∃ p, given t p) := by
  have absent := fun p h => noneYet p (reception prior p h)
  refine ⟨⟨preexists,absent⟩,?_⟩
  intro dependence
  obtain ⟨p,received⟩ := dependence prior preexists
  exact absent p received

/-- I.18. Communication without a beginning, and the question of a son of both. SCTA pll1d18c3-d1e3500. -/
theorem eternal_communication_of_essence_through_birth_and_procession_does_not_make_the_spirit_a_son {Person : Type}
    (son spirit : Person)
    (eternalNature unchanged begotten fromAnother : Person → Prop)
    (nativity : eternalNature son ∧ unchanged son ∧ begotten son)
    (procession : eternalNature spirit ∧ unchanged spirit ∧ fromAnother spirit)
    (mode : ¬ begotten spirit) :
    (eternalNature son ∧ eternalNature spirit ∧ unchanged son ∧ unchanged spirit) ∧ ¬ (∀ p, eternalNature p → begotten p) ∧ ¬ (∀ p, ¬ begotten p → ¬ fromAnother p) := by
  exact ⟨⟨nativity.1,procession.1,nativity.2.1,procession.2.1⟩,fun all => mode (all _ procession.1),fun all => all _ mode procession.2.2⟩

/-- I.18. Receiving the whole essence and the ground of personal names. SCTA pll1d18c3-d1e3538. -/
theorem the_origin_through_which_the_person_has_divinity_does_not_give_the_personal_title_to_every_bearer_of_that_divinity {Person : Type}
    (father son spirit : Person)
    (divine isSon isGift : Person → Prop)
    (commonNature : divine father ∧ divine son ∧ divine spirit)
    (fatherhood : ¬ isSon father ∧ ¬ isGift father)
    (nativity : isSon son)
    (procession : isGift spirit) :
    (divine son ∧ isSon son ∧ divine spirit ∧ isGift spirit) ∧ ¬ (∀ p, divine p → isSon p) ∧ ¬ (∀ p, divine p → isGift p) := by
  have distinction := common_divinity_does_not_give_every_bearer_the_name_son father divine isSon commonNature.1 fatherhood.1
  exact ⟨⟨commonNature.2.1,nativity,commonNature.2.2,procession⟩,distinction,fun all => fatherhood.2 (all _ commonNature.1)⟩

/-- I.18. One entire divine nature communicated in distinguishable origins. SCTA pll1d18c3-d1e3561. -/
theorem the_communication_of_the_whole_nature_keeps_the_nature_one_while_preserving_the_distinct_origins_of_son_and_spirit {Person Nature : Type}
    (father son spirit : Person)
    (wholeNature : Person → Nature)
    (born : Person → Prop)
    (generation : wholeNature son = wholeNature father)
    (procession : wholeNature spirit = wholeNature father)
    (origins : born son ∧ ¬ born spirit) :
    wholeNature son = wholeNature spirit ∧ son ≠ spirit ∧ ¬ (∀ x y, wholeNature x = wholeNature y → x = y) := by
  have nature := generation.trans procession.symm
  have distinct : son ≠ spirit := fun eq => origins.2 (eq ▸ origins.1)
  exact ⟨nature,distinct,fun collapse => distinct (collapse _ _ nature)⟩

/-- I.18. Hilary on cutting off and the Master’s extension to procession. SCTA pll1d18c3-d1e3541. -/
theorem hilarys_exclusion_of_severance_and_stretching_in_the_sons_birth_supports_a_separate_scholastic_application_to_procession {Mode : Type}
    (nativity procession : Mode)
    (intact extended loses requiresLoss requiresStretch : Mode → Prop)
    (full : intact nativity ∧ intact procession)
    (unchanged : ∀ m, intact m → ¬ loses m)
    (unextended : ¬ extended nativity ∧ ¬ extended procession)
    (severance : ∀ m, requiresLoss m → loses m)
    (stretch : ∀ m, requiresStretch m → extended m) :
    (¬ requiresLoss nativity ∧ ¬ requiresStretch nativity) ∧ (¬ requiresLoss procession ∧ ¬ requiresStretch procession) := by
  exact ⟨⟨fun h => unchanged _ full.1 (severance _ h),fun h => unextended.1 (stretch _ h)⟩,⟨fun h => unchanged _ full.2 (severance _ h),fun h => unextended.2 (stretch _ h)⟩⟩

/-- I.18. One gift described from the giver and from those receiving it. SCTA pll1d18c4-d1e3480. -/
theorem being_of_the_giver_and_of_the_recipients_can_belong_to_one_gift_without_making_the_recipients_its_givers {Person Gift : Type}
    (giver beneficiary : Person)
    (salvation : Gift)
    (gave received : Person → Gift → Prop)
    (isOf : Gift → Person → Prop)
    (giving : gave giver salvation)
    (receipt : received beneficiary salvation)
    (different : ¬ gave beneficiary salvation)
    (source : ∀ p g, gave p g → isOf g p)
    (grantee : ∀ p g, received p g → isOf g p) :
    (isOf salvation giver ∧ isOf salvation beneficiary) ∧ giver ≠ beneficiary ∧ ¬ (∀ p, isOf salvation p → gave p salvation) := by
  have origin := source _ _ giving
  have theirs := grantee _ _ receipt
  exact ⟨⟨origin,theirs⟩,fun eq => different (eq ▸ giving),fun all => different (all _ theirs)⟩

/-- I.18. A new temporal reference of one enduring personal gift. SCTA pll1d18c4-d1e3477. -/
theorem an_unchanged_divine_gift_can_acquire_a_new_temporal_reference_when_a_recipient_first_receives_it {Time Nature : Type}
    (early later : Time)
    (nature : Time → Nature)
    (receives relativeGift : Time → Prop)
    (fixed : nature early = nature later)
    (before : ¬ receives early)
    (after : receives later)
    (nameByReceipt : ∀ t, relativeGift t ↔ receives t) :
    (¬ relativeGift early ∧ relativeGift later) ∧ ¬ (∀ x y, nature x = nature y → (relativeGift x ↔ relativeGift y)) := by
  have prior := fun h => before ((nameByReceipt early).1 h)
  have subsequent := (nameByReceipt later).2 after
  exact ⟨⟨prior,subsequent⟩,fun all => prior ((all _ _ fixed).2 subsequent)⟩

/-- I.18. The possessive attached to spirit and to the full personal title. SCTA pll1d18c5-d1e3480. -/
theorem sharing_the_word_spirit_does_not_transfer_the_recipient_possessive_to_the_proper_title_holy_spirit {Expression Person Spirit : Type}
    (ordinary fullName : Expression)
    (recipient : Person)
    (refers : Expression → Spirit)
    (allowed : Expression → Person → Prop)
    (oneSpirit : refers ordinary = refers fullName)
    (usage : allowed ordinary recipient ∧ ¬ allowed fullName recipient) :
    ordinary ≠ fullName ∧ ¬ (∀ x y, refers x = refers y → (allowed x recipient ↔ allowed y recipient)) := by
  exact ⟨fun eq => usage.2 (eq ▸ usage.1),fun all => usage.2 ((all _ _ oneSpirit).1 usage.1)⟩

/-- I.18. What follows if temporal self-giving grounds a reference to oneself. SCTA pll1d18c6-d1e3477. -/
theorem the_self_relation_proposed_under_the_rule_of_temporal_giving_is_distinct_from_self_origin {Person : Type}
    (spirit : Person)
    (gives giverReference originates : Person → Person → Prop)
    (selfGift : gives spirit spirit)
    (referenceRule : ∀ p q, gives p q → giverReference q p)
    (noSelfOrigin : ∀ p, ¬ originates p p) :
    giverReference spirit spirit ∧ ¬ originates spirit spirit ∧ ¬ (∀ p q, giverReference p q → originates p q) := by
  have relation := the_deferred_argument_from_self_giving_yields_a_self_relation spirit gives giverReference selfGift referenceRule
  have excluded := noSelfOrigin spirit
  exact ⟨relation,excluded,fun all => excluded (all _ _ relation)⟩

end Lombard
