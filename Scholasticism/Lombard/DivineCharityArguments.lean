import Scholasticism.Lombard.EternalBirthArguments
namespace Lombard

/-- I.10.2 §1. A scriptural example supports the existence of wide and narrow senses. -/
theorem the_two_uses_of_law_differ_in_extension {Writing : Type}
    (prophetic : Writing)
    (oldTestament mosaic wideLaw narrowLaw : Writing → Prop)
    (prophet : oldTestament prophetic)
    (outsidePentateuch : ¬ mosaic prophetic)
    (wide : ∀ w, oldTestament w → wideLaw w)
    (narrow : ∀ w, narrowLaw w → mosaic w) :
    ∃ w, wideLaw w ∧ ¬ narrowLaw w := by
  exact ⟨prophetic, wide prophetic prophet, fun h => outsidePentateuch (narrow prophetic h)⟩

/-- I.10.2 §3. By cases the origin predicate excludes the underived Father but leaves the two from him. -/
theorem charity_from_god_excludes_the_father_as_this_personal_referent {Person : Type}
    (father son spirit charity : Person)
    (fromGod : Person → Prop)
    (names : charity = father ∨ charity = son ∨ charity = spirit)
    (origin : fromGod charity)
    (underived : ¬ fromGod father) :
    charity = son ∨ charity = spirit := by
  rcases names with hf | hs | hh
  · exact (underived (hf ▸ origin)).elim
  · exact Or.inl hs
  · exact Or.inr hh

/-- I.10.2 §3. The inference from common effect requires the exegetical identification of the gift. -/
theorem johns_identification_of_the_one_gift_connects_love_and_spirit {Gift : Type}
    (love spirit : Gift)
    (designatedAsGiftOfAbiding : Gift → Prop)
    (loveReading : designatedAsGiftOfAbiding love)
    (spiritReading : designatedAsGiftOfAbiding spirit)
    (sameGift : ∀ a b, designatedAsGiftOfAbiding a → designatedAsGiftOfAbiding b → a = b) :
    love = spirit := by
  exact sameGift love spirit loveReading spiritReading

/-- I.10.3. An exclusive reference of charity would make the Son the son of the Spirit. -/
theorem son_of_his_love_excludes_an_exclusively_spiritual_referent {Person : Type}
    (son spirit referent : Person)
    (divineLove : Person → Prop)
    (sonOf : Person → Person → Prop)
    (colossians : sonOf son referent)
    (description : divineLove referent)
    (personal : ¬ sonOf son spirit) :
    ¬ (∀ p, divineLove p → p = spirit) := by
  intro exclusive
  exact personal (exclusive referent description ▸ colossians)

/-- I.10 c.2, SCTA pll1d10c2-d1e3645. The two divine predications preclude treating charity as something without substantial reality. -/
theorem the_communion_named_charity_cannot_be_denied_substantial_reality_under_the_given_predications {Reality : Type}
    (god communion : Reality)
    (substantial : Reality → Prop)
    (godIsCharity : god = communion)
    (godIsSubstance : substantial god) :
    ¬ (∀ x, x = communion → ¬ substantial x) := by
  intro denial
  exact denial god godIsCharity godIsSubstance

/-- I.10. Augustine first excludes the two exclusive readings of whose Spirit he is, then offers the relation to both as revealing their mutual love. SCTA pll1d10c1-d1e3489. -/
theorem the_spirit_of_two_distinct_persons_cannot_be_restricted_to_either_one_as_his_spirit_alone {Person : Type}
    (father son spirit : Person)
    (spiritOf : Person → Person → Prop)
    (ofAlone : Person → Person → Prop)
    (persons : father ≠ son)
    (first : spiritOf spirit father)
    (second : spiritOf spirit son)
    (exclusive : ∀ x y z, ofAlone x y → spiritOf x z → z = y) :
    (∃ x y, x ≠ y ∧ spiritOf spirit x ∧ spiritOf spirit y) ∧ ¬ ofAlone spirit father ∧ ¬ ofAlone spirit son := by
  exact ⟨⟨father,son,persons,first,second⟩,fun only => persons (exclusive spirit father son only second).symm,fun only => persons (exclusive spirit son father only first)⟩

/-- I.10. First Corinthians 1:24 names Christ as the wisdom of God. Augustine contrasts this explicit personal subject with the possibilities left by God is love in 1 John 4:8. SCTA pll1d10c2-d1e3492. -/
theorem pauls_naming_of_christ_identifies_a_person_while_johns_common_divine_subject_leaves_more_than_one_personal_reading_open {Person Nature : Type}
    (father son christ : Person)
    (nature : Person → Nature)
    (charity : Nature → Prop)
    (namedInPaul : Person → Prop)
    (paul : ∀ x, namedInPaul x ↔ x = christ)
    (confession : christ = son)
    (persons : father ≠ son)
    (shared : nature father = nature son)
    (essential : charity (nature son)) :
    (namedInPaul son ∧ ¬ namedInPaul father) ∧ (charity (nature father) ∧ charity (nature son)) ∧ ¬ (∀ x y, charity (nature x) → charity (nature y) → x = y) := by
  have explicitSon := (paul son).2 confession.symm
  have excluded : ¬ namedInPaul father := fun h => persons (((paul father).1 h).trans confession)
  have common : charity (nature father) := shared ▸ essential
  exact ⟨⟨explicitSon,excluded⟩,⟨common,essential⟩,fun unique => persons (unique father son common essential)⟩

/-- I.10. The Psalter commentary transmitted under Jerome reads the opening of Psalm 17 through the mutual reference of Father and Son and the one divine power. Lombard excerpts the interpretation of their mutual love. SCTA pll1d10c2-d1e3586. -/
theorem the_relative_names_in_the_psalms_address_distinguish_the_two_lovers_without_dividing_their_divine_power {Person Nature Power : Type}
    (father son : Person)
    (nature : Person → Nature)
    (power : Nature → Power)
    (begottenOf addresses : Person → Person → Prop)
    (birth : begottenOf son father)
    (irreflexive : ∀ x, ¬ begottenOf x x)
    (vocative : addresses son father)
    (oneNature : nature son = nature father) :
    (addresses son father ∧ son ≠ father ∧ power (nature son) = power (nature father)) ∧ ¬ (∀ x y, addresses x y → x ≠ y → power (nature x) ≠ power (nature y)) := by
  have distinct : son ≠ father := fun eq => irreflexive father (eq ▸ birth)
  have common := congrArg power oneNature
  exact ⟨⟨vocative,distinct,common⟩,fun divide => divide son father vocative distinct common⟩

/-- I.10. Augustine distinguishes the two who love from the communion in which they are joined, while expressly placing the Spirit in the same substantial unity. SCTA pll1d10c2-d1e3605. -/
theorem the_two_lovers_can_both_be_charity_in_substance_while_personal_communion_is_distinguished_from_either_lover {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (charity : Nature → Prop)
    (personalCommunion : Person → Prop)
    (oneFather : nature father = nature spirit)
    (oneSon : nature son = nature spirit)
    (essential : charity (nature spirit))
    (personal : personalCommunion spirit)
    (fatherDistinct : father ≠ spirit)
    (sonDistinct : son ≠ spirit)
    (proper : ∀ p, personalCommunion p → p = spirit) :
    (charity (nature father) ∧ charity (nature son) ∧ charity (nature spirit)) ∧ (personalCommunion spirit ∧ ¬ personalCommunion father ∧ ¬ personalCommunion son) ∧ ¬ (∀ p, charity (nature p) → personalCommunion p) := by
  have paternal := charity_is_common_and_also_a_personal_name father spirit nature charity personalCommunion oneFather essential personal fatherDistinct proper
  have filial := charity_is_common_and_also_a_personal_name son spirit nature charity personalCommunion oneSon essential personal sonDistinct proper
  exact ⟨⟨paternal.1,filial.1,paternal.2.1⟩,⟨paternal.2.2.1,paternal.2.2.2,filial.2.2.2⟩,fun all => filial.2.2.2 (all son filial.1)⟩

/-- I.10. The same wisdom and charity of all three are compatible with two personal uses, one of the Word and the other of the Spirit. SCTA pll1d10c1-d1e3537. -/
theorem wisdom_and_charity_can_be_each_one_essential_reality_for_the_three_while_their_proper_personal_names_differ {Person Nature : Type}
    (father son spirit : Person)
    (wisdom charity : Person → Nature)
    (word bond : Person → Prop)
    (one : ∀ p, wisdom p = wisdom father ∧ charity p = charity father)
    (personal : word son ∧ bond spirit)
    (onlyWord : ∀ p, word p → p = son)
    (onlyBond : ∀ p, bond p → p = spirit)
    (distinct : son ≠ spirit) :
    (wisdom son = wisdom spirit ∧ charity son = charity spirit) ∧ (word son ∧ ¬ bond son) ∧ (bond spirit ∧ ¬ word spirit) := by
  exact ⟨⟨(one son).1.trans (one spirit).1.symm,(one son).2.trans (one spirit).2.symm⟩,⟨personal.1,fun h => distinct (onlyBond son h)⟩,personal.2,fun h => distinct (onlyWord spirit h).symm⟩

/-- I.10. Augustine witnesses broad law in the attribution of an Isaianic text by Paul and a psalm by the Lord, then compares the double use of prophets when the Psalms are separately named. SCTA pll1d10c2-d1e3477. -/
theorem the_apostles_prophet_and_the_lords_psalm_are_witnesses_to_the_broader_sense_of_law {Writing : Type}
    (isaiah psalm : Writing)
    (old mosaic wideLaw narrowLaw broadProphets narrowProphets : Writing → Prop)
    (witnesses : old isaiah ∧ old psalm)
    (outside : ¬ mosaic isaiah ∧ ¬ mosaic psalm)
    (wide : ∀ w, old w → wideLaw w)
    (narrow : ∀ w, narrowLaw w → mosaic w)
    (lists : broadProphets psalm ∧ ¬ narrowProphets psalm) :
    (wideLaw isaiah ∧ ¬ narrowLaw isaiah) ∧ (wideLaw psalm ∧ ¬ narrowLaw psalm) ∧ (∃ w, broadProphets w ∧ ¬ narrowProphets w) ∧ (∃ w, wideLaw w ∧ ¬ narrowLaw w) := by
  have general := the_two_uses_of_law_differ_in_extension isaiah old mosaic wideLaw narrowLaw witnesses.1 outside.1 wide narrow
  exact ⟨⟨wide isaiah witnesses.1,fun h => outside.1 (narrow isaiah h)⟩,⟨wide psalm witnesses.2,fun h => outside.2 (narrow psalm h)⟩,⟨psalm,lists⟩,general⟩

/-- I.10. The love with which God first loved people supplies the ground of the admonition about mutual human love. Augustine expressly distinguishes the direction of these relations. SCTA pll1d10c2-d1e3492. -/
theorem the_command_to_love_in_response_to_being_loved_does_not_make_the_recipients_the_prior_donors_of_divine_love {Person : Type}
    (god first second : Person)
    (firstLoves shouldLove : Person → Person → Prop)
    (gift : firstLoves god first ∧ firstLoves god second)
    (response : ∀ a b, firstLoves god a → firstLoves god b → shouldLove a b)
    (priority : ¬ firstLoves first god) :
    (shouldLove first second ∧ shouldLove second first) ∧ ¬ (∀ a b, firstLoves a b → firstLoves b a) := by
  exact ⟨⟨response first second gift.1 gift.2,response second first gift.2 gift.1⟩,fun universal => priority (universal god first gift.1)⟩

/-- I.10. God from God initially removes the Father without choosing between the Son and the Spirit. The later identification with the same indwelling gift removes the remaining ambiguity. SCTA pll1d10c2-d1e3492. -/
theorem the_first_two_johannine_predications_do_not_choose_between_the_two_from_god_but_the_identified_gift_does {Person : Type}
    (father son spirit love : Person)
    (origin givenForAbiding : Person → Prop)
    (candidates : love = father ∨ love = son ∨ love = spirit)
    (source : origin love)
    (underived : ¬ origin father)
    (firstGift : givenForAbiding love)
    (secondGift : givenForAbiding spirit)
    (unity : ∀ x y, givenForAbiding x → givenForAbiding y → x = y)
    (different : son ≠ spirit) :
    (love = son ∨ love = spirit) ∧ love = spirit ∧ love ≠ son := by
  have firstStep := charity_from_god_excludes_the_father_as_this_personal_referent father son spirit love origin candidates source underived
  have secondStep := johns_identification_of_the_one_gift_connects_love_and_spirit love spirit givenForAbiding firstGift secondGift unity
  exact ⟨firstStep,secondStep,fun eq => different (eq.symm.trans secondStep)⟩

/-- I.10. The distinct question about the charity with which a human loves God is reserved. An identification within the divine pair does not settle this further personal predication by itself. SCTA pll1d10c2-d1e3567. -/
theorem mutual_divine_love_is_determined_without_yet_deciding_the_identity_of_the_humans_principle_of_loving {Love : Type}
    (spirit created : Love)
    (reciprocal : Love)
    (humanA humanB : Love)
    (inside : reciprocal = spirit)
    (different : created ≠ spirit)
    (first : humanA = spirit)
    (second : humanB = created) :
    (reciprocal = spirit ∧ humanA = reciprocal) ∧ (reciprocal = spirit ∧ humanB ≠ reciprocal) ∧ humanA ≠ humanB := by
  refine ⟨⟨inside,first.trans inside.symm⟩,⟨inside,fun eq => different (second.symm.trans (eq.trans inside))⟩,?_⟩
  intro eq
  exact different (second.symm.trans (eq.symm.trans first))

/-- I.10. The unity in which Father and Son love each other is their own by essence and does not depend on a superior donor by participation. SCTA pll1d10c2-d1e3605. -/
theorem mutual_love_in_the_one_divine_nature_excludes_dependence_on_a_superior_donor_for_that_unity {Person : Type}
    (father son : Person)
    (love : Person → Person → Prop)
    (essential borrowed : Person → Prop)
    (givesFromAbove : Person → Person → Prop)
    (reciprocal : love father son ∧ love son father)
    (own : essential father ∧ essential son)
    (opposition : ∀ p, essential p → ¬ borrowed p)
    (dependency : ∀ donor p, givesFromAbove donor p → borrowed p) :
    (love father son ∧ love son father) ∧ ¬ (∃ donor, givesFromAbove donor father ∨ givesFromAbove donor son) := by
  refine ⟨reciprocal,?_⟩
  rintro ⟨donor,h | h⟩
  · exact opposition father own.1 (dependency donor father h)
  · exact opposition son own.2 (dependency donor son h)

/-- I.10. Augustine allows friendship and prefers charity for the one consubstantial, coeternal communion. Counting descriptions adds no fourth person. SCTA pll1d10c2-d1e3645. -/
theorem another_name_for_the_one_communion_does_not_add_a_fourth_person_to_the_two_lovers_and_their_love {Person Title : Type}
    (father son spirit : Person)
    (friendship charity : Title)
    (refers : Title → Person)
    (counts : Person → Prop)
    (descriptions : refers friendship = spirit ∧ refers charity = spirit)
    (given : counts father ∧ counts son ∧ counts spirit)
    (scope : ∀ p, counts p → p = father ∨ p = son ∨ p = spirit) :
    (counts (refers friendship) ∧ refers friendship = refers charity) ∧ ¬ (∃ p, counts p ∧ p ≠ father ∧ p ≠ son ∧ p ≠ refers charity) := by
  refine ⟨⟨descriptions.1 ▸ given.2.2,descriptions.1.trans descriptions.2.symm⟩,?_⟩
  rintro ⟨p,h,hf,hs,hh⟩
  rcases scope p h with eq | eq | eq
  · exact hf eq
  · exact hs eq
  · exact hh (eq.trans descriptions.2.symm)

/-- I.10. Both father and son receive spirit and holy as common predicates. Conjoining them does not distribute the proper personal name to every person who satisfies the two descriptions. SCTA pll1d10c3-d1e3480. -/
theorem the_personal_title_holy_spirit_cannot_be_distributed_merely_from_the_common_predications_spirit_and_holy {Person : Type}
    (father son spirit : Person)
    (spiritual holy named : Person → Prop)
    (common : spiritual father ∧ holy father ∧ spiritual son ∧ holy son)
    (designation : named spirit)
    (proper : ∀ p, named p → p = spirit)
    (different : father ≠ spirit ∧ son ≠ spirit) :
    (¬ named father ∧ ¬ named son ∧ named spirit) ∧ ¬ (∀ p, spiritual p → holy p → named p) := by
  have fp := fun h => different.1 (proper father h)
  have sp := fun h => different.2 (proper son h)
  exact ⟨⟨fp,sp,designation⟩,fun h => fp (h father common.1 common.2.1)⟩

/-- I.10. Lombard’s distinction I.5 and his Pauline gloss read the son of his love through the Father’s substance. I.10 uses the same verse against exclusive personal charity. SCTA pll1d10c3-d1e3480. -/
theorem the_fathers_essential_charity_in_colossians_is_consistent_with_naming_the_spirit_personally_and_excludes_the_spirits_paternity {Person Reality : Type}
    (father son spirit : Person)
    (love nature : Person → Reality)
    (fromReality : Person → Reality → Prop)
    (divineLove : Person → Prop)
    (sonOf : Person → Person → Prop)
    (simple : love father = nature father)
    (source : fromReality son (love father))
    (paternity : sonOf son father)
    (charity : divineLove father)
    (noBirth : ¬ sonOf son spirit) :
    fromReality son (nature father) ∧ ¬ (∀ p, divineLove p → p = spirit) ∧ father ≠ spirit := by
  have reality := simplicity_allows_the_fathers_charity_and_substance_to_supply_the_same_essential_description_in_colossians father son love nature fromReality simple source
  have many := son_of_his_love_excludes_an_exclusively_spiritual_referent son spirit father divineLove sonOf paternity charity noBirth
  exact ⟨reality.1,many,fun eq => noBirth (eq ▸ paternity)⟩

end Lombard
