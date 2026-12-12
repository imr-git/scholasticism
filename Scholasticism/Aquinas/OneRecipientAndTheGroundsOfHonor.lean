import Scholasticism.Lombard.AdorationAndNaturalSonshipArguments
import Scholasticism.Aquinas.WorshipAndMediation
import Scholasticism.Aquinas.SubjectionAndPrayer

namespace Aquinas.OneRecipientAndTheGroundsOfHonor

/-- III.25.1 arg. 1 and ad 1. In Trinitarian predication a common ground applies to personally distinct recipients. In Christ distinct grounds have one personal recipient. Neither example licenses converting one kind of unity into the other. -/
theorem the_two_unities_of_honor_place_their_quantifiers_over_different_terms {Ground Person : Type}
    (father son spirit : Person)
    (deity createdGrace : Ground)
    (groundsHonor : Person → Ground → Prop)
    (christRecipient : Ground → Person)
    (three : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    (common : groundsHonor father deity ∧ groundsHonor son deity ∧ groundsHonor spirit deity)
    (human : christRecipient createdGrace = son)
    (divine : christRecipient deity = son)
    (different : createdGrace ≠ deity) :
    (∀ p, p = christRecipient createdGrace ∨ p = christRecipient deity ↔ p = son) ∧ createdGrace ≠ deity ∧ (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ groundsHonor a deity ∧ groundsHonor b deity ∧ groundsHonor c deity) ∧ ¬ (∀ a b g, groundsHonor a g → groundsHonor b g → a = b) := by
  obtain ⟨unique,distinct⟩ := Aquinas.WorshipAndMediation.many_reasons_for_honour_can_terminate_in_exactly_one_person son createdGrace deity christRecipient human divine different
  exact ⟨unique,distinct,⟨father,son,spirit,three.1,three.2.1,three.2.2,common⟩,fun h => three.1 (h _ _ _ common.1 common.2.1)⟩

/-- III.25.1 arg. 2, co. and ad 2. The deeds account for the reasons for honor. Counting the deeds counts the recipients only if the assignment of deeds to persons is injective. -/
theorem two_distinct_operations_that_merit_honor_can_belong_to_the_same_person {Operation Person : Type}
    (human divine : Operation)
    (christ : Person)
    (agent : Operation → Person)
    (honorable : Operation → Prop)
    (two : human ≠ divine)
    (firstDeed : honorable human)
    (secondDeed : honorable divine)
    (humanAgent : agent human = christ)
    (divineAgent : agent divine = christ) :
    (∃ a b, a ≠ b ∧ honorable a ∧ honorable b ∧ agent a = agent b) ∧ ¬ (∀ a b, honorable a → honorable b → agent a = agent b → a = b) := by
  have same := humanAgent.trans divineAgent.symm
  exact ⟨⟨_,_,two,firstDeed,secondDeed,same⟩,fun h => two (h _ _ firstDeed secondDeed same)⟩

/-- III.25.1 arg. 3 and ad 3. The objector argues that union removes none of the soul’s dignity. Model the supposition of a separately subsisting human subject and the actual union as two cases. The set of excellences can increase even though predication of the principal honor changes. -/
theorem a_new_personal_reference_can_coexist_with_the_retention_of_every_previous_excellence {Case Ground Person : Type}
    (consideredAlone united : Case)
    (word humanSupposit : Person)
    (wisdom newGift : Ground)
    (excellent : Case → Ground → Prop)
    (recipient : Case → Person)
    (prior : excellent consideredAlone wisdom)
    (retained : ∀ g, excellent consideredAlone g → excellent united g)
    (additional : excellent united newGift)
    (absent : ¬ excellent consideredAlone newGift)
    (hypothetical : recipient consideredAlone = humanSupposit)
    (actual : recipient united = word)
    (distinct : word ≠ humanSupposit) :
    excellent united wisdom ∧ (∃ g, excellent united g ∧ ¬ excellent consideredAlone g) ∧ recipient consideredAlone ≠ recipient united ∧ ¬ ((∀ g, excellent consideredAlone g → excellent united g) → recipient consideredAlone = recipient united) := by
  have different : recipient consideredAlone ≠ recipient united := fun eq => distinct (actual.symm.trans (eq.symm.trans hypothetical))
  exact ⟨retained _ prior,⟨_,additional,absent⟩,different,fun h => different (h retained)⟩

/-- III.25.1 s.c. and co. The synodal condemnation concerns introducing the assumed man as a second personal subject alongside the Word. Lombard III.9 gives the corresponding exclusion of a fourth personal recipient. -/
theorem honoring_the_word_in_his_flesh_gives_no_second_recipient_beside_the_trinity {Person : Type}
    (father word spirit fleshRule wordRule : Person)
    (amongThree : Person → Prop)
    (reference : fleshRule = word)
    (identity : wordRule = word)
    (trinity : ∀ p, amongThree p ↔ p = father ∨ p = word ∨ p = spirit) :
    fleshRule = wordRule ∧ amongThree fleshRule ∧ ¬ (fleshRule ≠ father ∧ fleshRule ≠ word ∧ fleshRule ≠ spirit) := by
  have stays := Lombard.honoring_the_humanity_in_the_hypostasis_of_the_word_introduces_no_fourth_person father word spirit fleshRule amongThree reference trinity
  exact ⟨reference.trans identity.symm,stays⟩

/-- III.25.1 co. and III.25.2 s.c., co. and ad 1. Aquinas compares the king’s garment and Christ’s flesh. The outward thing through which honor is given need not supply its formal ground. The gloss on the footstool similarly directs attention to the person honored. -/
theorem honor_directed_through_an_outward_sign_can_reach_a_recipient_of_a_different_kind {Act Person Sign : Type}
    (gesture : Act)
    (sign : Sign)
    (king : Person)
    (through : Act → Sign)
    (represents : Sign → Person)
    (recipient : Act → Person)
    (royal : Person → Prop)
    (intrinsicRoyalty : Sign → Prop)
    (visible : through gesture = sign)
    (reference : represents sign = king)
    (indirect : ∀ a, recipient a = represents (through a))
    (kingship : royal king)
    (cloth : ¬ intrinsicRoyalty sign) :
    recipient gesture = king ∧ royal (recipient gesture) ∧ ¬ (∀ a, royal (recipient a) → intrinsicRoyalty (through a)) := by
  have e := (indirect gesture).trans ((congrArg represents visible).trans reference)
  have h : royal (recipient gesture) := e ▸ kingship
  exact ⟨e,h,fun all => cloth (visible ▸ all _ h)⟩

/-- III.25.2 arg. 2, s.c. and joint ad 2. Romans 1 condemns service directed to the creature as such. The Christological case identifies the subsistent recipient with the Word. This explicitly reuses Lombard’s response to the same objection. -/
theorem the_created_character_of_the_ground_leaves_open_who_receives_the_act_of_worship {Act Ground Person : Type}
    (act : Act)
    (humanity : Ground)
    (word : Person)
    (target : Act → Person)
    (creator merelyCreated : Person → Prop)
    (created : Ground → Prop)
    (attends : Act → Ground → Prop)
    (charge : Act → Prop)
    (union : target act = word)
    (deity : creator word)
    (exclusion : ∀ p, creator p → ¬ merelyCreated p)
    (chargeCondition : ∀ a, charge a → merelyCreated (target a))
    (nature : created humanity)
    (directed : attends act humanity) :
    creator (target act) ∧ ¬ charge act ∧ ¬ (∀ a g, attends a g → created g → charge a) := by
  obtain ⟨recipient,no⟩ := Lombard.the_creature_only_objection_depends_on_the_recipient_being_the_created_nature_alone word act target creator merelyCreated charge union deity exclusion chargeCondition
  exact ⟨recipient,no,fun h => no (h _ _ directed nature)⟩

/-- III.25.2 co. and joint ad 2. Latria belongs on the ground of divinity, and dulia on the ground of the gifts of the humanity. The recipient is one in both cases. The Psalm gloss likewise mentions distinct grounds of honor to one Lord. -/
theorem the_same_subsistent_recipient_can_receive_latria_and_dulia_for_distinct_grounds {Ground Person : Type}
    (christ : Person)
    (deity humanity : Ground)
    (latria dulia : Person → Ground → Prop)
    (divine : latria christ deity)
    (created : dulia christ humanity)
    (reservation : ¬ latria christ humanity) :
    deity ≠ humanity ∧ (∃ p, latria p deity ∧ dulia p humanity) ∧ ¬ (∀ p g, dulia p g → latria p g) := by
  obtain ⟨d,l,v⟩ := Aquinas.WorshipAndMediation.worship_of_the_incarnate_word_can_be_specified_by_its_ground christ deity humanity latria dulia divine created reservation
  exact ⟨d,⟨christ,l,v⟩,fun h => reservation (h _ _ v)⟩

/-- III.25.2 arg. 1 and ad 1. The mental distinction proposed by Damascene concerns a nature and its gifted excellence. Another actual personal recipient would require another hypostasis. Comparing two descriptions of one person does not add one. -/
theorem considering_the_humanity_in_abstraction_does_not_create_a_second_person_to_receive_hyperdulia {Description Person : Type}
    (human divine : Description)
    (word : Person)
    (subject : Description → Person)
    (created exceptionalVeneration : Description → Prop)
    (createdHuman : created human)
    (uncreated : ¬ created divine)
    (excellent : exceptionalVeneration human)
    (one : subject human = word)
    (other : subject divine = word) :
    human ≠ divine ∧ subject human = subject divine ∧ (∃ d, subject d = word ∧ exceptionalVeneration d) ∧ ¬ (∀ a b, subject a = subject b → created a → created b) := by
  have same := one.trans other.symm
  exact ⟨fun e => uncreated (e ▸ createdHuman),same,⟨human,one,excellent⟩,fun h => uncreated (h _ _ same createdHuman)⟩

/-- III.25.2 arg. 3 and the common reply to objections 2–3. Read the appeal to the lesser rank of Christ as man with III.20.1. The received distinction preserves human service, divine equality, and the restriction of latria to its divine ground. -/
theorem being_less_than_the_father_in_the_human_respect_leaves_the_ground_of_divine_honor_intact {Respect : Type}
    (human divine : Respect)
    (available serves equal latria : Respect → Prop)
    (obeys : serves human)
    (shared : equal divine)
    (excludes : ∀ r, equal r → ¬ serves r)
    (live : available divine)
    (ground : ∀ r, equal r → latria r)
    (limit : ∀ r, serves r → ¬ latria r) :
    serves human ∧ ¬ (∀ r, available r → serves r) ∧ latria divine ∧ ¬ latria human ∧ human ≠ divine := by
  obtain ⟨h,distinct⟩ := Aquinas.SubjectionAndPrayer.qualifying_service_preserves_divine_equality human divine available serves equal obeys shared excludes live
  have l := ground _ shared
  have no := limit _ h
  exact ⟨h,distinct,l,no,fun eq => no (eq ▸ l)⟩

end Aquinas.OneRecipientAndTheGroundsOfHonor
