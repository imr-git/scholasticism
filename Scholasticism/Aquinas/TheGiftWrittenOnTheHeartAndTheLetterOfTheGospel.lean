import Scholasticism.Aquinas.MoralNewLaw
import Scholasticism.Lombard.OathObligationAndGraceArguments
import Scholasticism.Aquinas.TheHouseholdReleaseAndThePreservationOfAName

namespace Aquinas.TheGiftWrittenOnTheHeartAndTheLetterOfTheGospel

/-- I-II.106.1, arg. 1. John 20:30–31 describes selected signs written so that the reader may believe. Calling the whole New Law written in its primary sense requires an additional identification. -/
theorem johns_purpose_for_committing_the_signs_to_writing_establishes_a_written_gospel_witness_that_can_serve_faith
    {T : Type}
    (signs : T)
    (written chosenForFaith belongsToGospel : T → Prop)
    (john : written signs ∧ chosenForFaith signs)
    (witness : ∀ t, chosenForFaith t → belongsToGospel t) :
    (written signs ∧ belongsToGospel signs) ∧ (∃ t, belongsToGospel t ∧ written t) := by
  have g := witness signs john.2
  exact ⟨⟨john.1,g⟩,signs,g,john.1⟩

/-- I-II.106.1, ad 1. Aquinas distinguishes what disposes the intellect and affection to grace from what directs the acts of someone living by grace. John 14 also qualifies the capacity of those who love the world. -/
theorem written_witness_to_christ_prepares_faith_and_the_exhortation_to_virtue_directs_the_use_of_grace
    {T : Type}
    (testimony precept : T)
    (pointsToChrist callsToVirtue preparesFaith directsUse : T → Prop)
    (gospel : pointsToChrist testimony ∧ callsToVirtue precept)
    (belief : ∀ t, pointsToChrist t → preparesFaith t)
    (action : ∀ t, callsToVirtue t → directsUse t) :
    preparesFaith testimony ∧ directsUse precept := ⟨belief testimony gospel.1,action precept gospel.2⟩

/-- I-II.106.1, arg. 2. Romans 2:14–15 describes people doing by nature what the law requires. The objection needs the converse that every inwardly given law is natural. -/
theorem the_inscription_of_natural_law_in_romans_does_not_identify_every_inward_law_with_it_without_a_converse
    {L : Type}
    (natural gospel : L)
    (inward byNature : L → Prop)
    (romans : inward natural ∧ byNature natural)
    (gift : inward gospel)
    (converse : ∀ l, inward l → byNature l) :
    byNature gospel ∧ byNature natural := ⟨converse gospel gift,romans.2⟩

/-- I-II.106.1, ad 2. The reply distinguishes what belongs to human nature from a gift superadded to nature. Assistance to fulfil a known obligation is an additional predicate of the gift. -/
theorem inward_instruction_by_nature_and_inward_assistance_by_gift_need_not_be_one_source_of_knowledge_and_power
    {L : Type}
    (natural gift : L)
    (inherent added guides assists inward : L → Prop)
    (twoSources : inherent natural ∧ added gift)
    (grounds : ∀ l, inherent l ∨ added l → inward l)
    (naturalNorm : ∀ l, inherent l → guides l ∧ ¬ added l)
    (grace : ∀ l, added l → guides l ∧ assists l) :
    (inward natural ∧ guides natural) ∧ (inward gift ∧ guides gift ∧ assists gift) ∧ natural ≠ gift := by
  have n := naturalNorm natural twoSources.1
  have g := grace gift twoSources.2
  exact ⟨⟨grounds natural (Or.inl twoSources.1),n.1⟩,⟨grounds gift (Or.inr twoSources.2),g⟩,fun eq => n.2 (eq ▸ twoSources.2)⟩

/-- I-II.106.1, arg. 3. Wisdom 7:27 attributes friendship with God and prophecy to wisdom entering holy souls across generations. The objection assumes a strictly chronological extension of the new covenant. -/
theorem the_prophets_made_friends_of_god_in_wisdom_would_defeat_a_definition_of_inward_grace_exclusive_to_a_later_historical_period
    {P : Type}
    (prophet : P)
    (earlier wisdomIndwells laterPeriod : P → Prop)
    (wisdom : earlier prophet ∧ wisdomIndwells prophet)
    (times : ∀ p, earlier p → ¬ laterPeriod p) :
    (wisdomIndwells prophet ∧ ¬ laterPeriod prophet) ∧ ¬ (∀ p, wisdomIndwells p → laterPeriod p) := by
  have n := times prophet wisdom.1
  exact ⟨⟨wisdom.2,n⟩,fun all => n (all prophet wisdom.2)⟩

/-- I-II.106.1, ad 3. Aquinas states that the Spirit’s grace is given through explicit or implicit faith in Christ. Earlier birth and theological membership answer different questions. -/
theorem an_earlier_recipient_of_grace_can_belong_to_the_new_covenant_through_implicit_faith_before_its_historical_promulgation
    {P : Type}
    (earlierBeliever : P)
    (prior receivesSpirit explicitFaith implicitFaith member : P → Prop)
    (history : prior earlierBeliever)
    (grace : receivesSpirit earlierBeliever)
    (mediation : ∀ p, receivesSpirit p → explicitFaith p ∨ implicitFaith p)
    (participation : ∀ p, explicitFaith p ∨ implicitFaith p → member p)
    (unarticulated : ¬ explicitFaith earlierBeliever) :
    (prior earlierBeliever ∧ implicitFaith earlierBeliever ∧ member earlierBeliever) ∧ ¬ (∀ p, member p → ¬ prior p) := by
  have faith := mediation earlierBeliever grace
  have m := participation earlierBeliever faith
  have i := faith.resolve_left unarticulated
  exact ⟨⟨history,i,m⟩,fun all => all earlierBeliever m history⟩

/-- I-II.106.1, s. c.. Hebrews 8 quotes Jeremiah 31 concerning the houses of Israel and Judah, then the inscription in mind and heart. The argument depends on the covenant of the promise being the new one. -/
theorem hebrews_identifies_jeremiahs_promised_covenant_and_its_inward_inscription_in_the_same_addressees
    {C P : Type}
    (promised evangelical : C)
    (israel : P)
    (addressed mind heart : C → P → Prop)
    (identity : promised = evangelical)
    (jeremiah : addressed promised israel)
    (hebrews : ∀ c p, addressed c p → mind c p ∧ heart c p) :
    mind evangelical israel ∧ heart evangelical israel := by
  rw [← identity]
  exact hebrews promised israel jeremiah

/-- I-II.106.1, co.. The earlier account distinguishes life-giving grace and instructions directing its use. Augustine identifies inward inscription with the Spirit’s presence and charity. The proof compares two distinct constituents within the one law. -/
theorem one_law_can_contain_both_an_inward_principle_and_a_written_instruction_without_giving_the_writing_primacy
    {E : Type}
    (grace teaching : E)
    (confersLife preparesUse principal secondary written inward belongs : E → Prop)
    (life : confersLife grace)
    (instruction : preparesUse teaching)
    (efficacy : ∀ e, confersLife e → principal e)
    (guidance : ∀ e, preparesUse e → secondary e)
    (sources : inward grace ∧ written teaching)
    (included : belongs grace ∧ belongs teaching)
    (rank : ∀ e, secondary e → ¬ principal e) :
    (belongs grace ∧ inward grace ∧ principal grace) ∧ (belongs teaching ∧ written teaching ∧ ¬ principal teaching) ∧ grace ≠ teaching := by
  have roles := Aquinas.MoralNewLaw.the_principal_element_of_the_new_law_is_inward confersLife preparesUse principal secondary grace teaching life instruction efficacy guidance
  have n := rank teaching roles.2
  exact ⟨⟨included.1,sources.1,roles.1⟩,⟨included.2,sources.2,n⟩,fun eq => n (eq ▸ roles.1)⟩

/-- I-II.106.2, arg. 1. Hebrews 5:9 concerns those who obey Christ, Romans 10:16 records that not all obey. The objection moves from failure in some recipients of preaching to the law’s efficacy. -/
theorem a_hearer_who_does_not_obey_the_gospel_falsifies_universal_obedience_after_hearing_without_settling_the_power_of_inward_grace
    {P : Type}
    (hearer : P)
    (hears obeys justified : P → Prop)
    (romans : hears hearer ∧ ¬ obeys hearer)
    (hebrews : ∀ p, justified p → obeys p) :
    (hears hearer ∧ ¬ justified hearer) ∧ ¬ (∀ p, hears p → justified p) := by
  have n := fun (h : justified hearer) => romans.2 (hebrews hearer h)
  exact ⟨⟨romans.1,n⟩,fun all => n (all hearer romans.1)⟩

/-- I-II.106.2, ad 1. The reply restricts the argument to the New Law considered secondarily as spoken or written. A witness lacking the gift is outside the antecedent of an assertion about recipients of the gift. -/
theorem the_disobedient_hearers_case_limits_the_sufficiency_of_outward_instruction_but_cannot_by_itself_test_the_effect_of_a_gift_he_lacks
    {P : Type}
    (hearer : P)
    (heard receivedGift justified : P → Prop)
    (externalDatum : heard hearer ∧ ¬ receivedGift hearer)
    (outcome : ¬ justified hearer) :
    ¬ (∀ p, heard p → justified p) ∧ (receivedGift hearer → justified hearer) := ⟨fun all => outcome (all hearer externalDatum.1),fun h => (externalDatum.2 h).elim⟩

/-- I-II.106.2, arg. 2. Romans 4 and Hebrews 10 compare liability under commands. The objection treats an increase of transgression or liability as a sign that the law did not justify. -/
theorem greater_liability_for_despite_after_a_greater_gift_does_not_itself_establish_absence_of_that_gift
    {C : Type}
    (former later : C)
    (greaterLiability : C → C → Prop)
    (helps : C → Prop)
    (hebrews : greaterLiability later former)
    (comparison : ∀ c d, greaterLiability c d → ¬ helps c) :
    ¬ helps later := comparison later former hebrews

/-- I-II.106.2, ad 2. Aquinas reserves complete confirmation for glory. He can therefore assign added ingratitude to someone who has received help and falls rather than using it. -/
theorem sufficient_aid_against_falling_and_confirmation_that_makes_a_fall_impossible_are_different_conditions
    {P : Type}
    (wayfarer : P)
    (receivesAid falls confirmed hasReasonForGratitude : P → Prop)
    (person : receivesAid wayfarer ∧ falls wayfarer)
    (security : ∀ p, confirmed p → ¬ falls p)
    (benefit : ∀ p, receivesAid p → hasReasonForGratitude p) :
    (receivesAid wayfarer ∧ ¬ confirmed wayfarer ∧ hasReasonForGratitude wayfarer) ∧ ¬ (∀ p, receivesAid p → ¬ falls p) := by
  exact ⟨⟨person.1,fun h => security wayfarer h person.2,benefit wayfarer person.1⟩,fun all => all wayfarer person.1 person.2⟩

/-- I-II.106.2, arg. 3. Romans 8 names God as the one who justifies. The objection needs an additional principle transferring efficacy whenever the giver is the same. -/
theorem one_divine_giver_entails_identical_justifying_effects_for_two_laws_only_if_the_mode_of_giving_is_irrelevant
    {L D : Type}
    (old newLaw : L)
    (god : D)
    (giver : L → D)
    (justifies : L → Prop)
    (source : giver old = god ∧ giver newLaw = god)
    (parity : ∀ x y, giver x = giver y → (justifies x ↔ justifies y)) :
    justifies old ↔ justifies newLaw := parity old newLaw (source.1.trans source.2.symm)

/-- I-II.106.2, ad 3. Second Corinthians 3 contrasts stone and living hearts, the ministry of condemnation and the ministry of the Spirit. The difference is compatible with one giver. -/
theorem the_same_god_can_give_an_outward_ministry_and_an_inward_ministry_with_different_effects
    {L D : Type}
    (letter gift : L)
    (god : D)
    (giver : L → D)
    (writtenOnStone givesSpirit worksJustice : L → Prop)
    (donor : giver letter = god ∧ giver gift = god)
    (distinction : writtenOnStone letter ∧ ¬ givesSpirit letter)
    (dispensation : givesSpirit gift)
    (work : ∀ l, givesSpirit l → worksJustice l) :
    (giver letter = giver gift ∧ writtenOnStone letter) ∧ (worksJustice gift ∧ ¬ givesSpirit letter) ∧ letter ≠ gift := by
  exact ⟨⟨donor.1.trans donor.2.symm,distinction.1⟩,⟨work gift dispensation,distinction.2⟩,fun eq => distinction.2 (eq ▸ dispensation)⟩

/-- I-II.106.2, s. c.. Romans 1:16 speaks of the believer’s salvation. Aquinas supplies the further premise that salvation presupposes justification. -/
theorem pauls_claim_about_the_gospel_as_divine_power_for_salvation_reaches_justification_through_the_order_of_salvation
    {P : Type}
    (believer : P)
    (hasFaith reachedBySavingPower justified : P → Prop)
    (faith : hasFaith believer)
    (romans : ∀ p, hasFaith p → reachedBySavingPower p)
    (orderDatum : ∀ p, reachedBySavingPower p → justified p) :
    reachedBySavingPower believer ∧ justified believer := by
  have s := romans believer faith
  exact ⟨s,orderDatum believer s⟩

/-- I-II.106.2, co.. Lombard supplies the moral, nonceremonial instance of a good command transgressed without grace. Aquinas extends the reasoning to the Gospel’s exterior letter, distinguishing external teaching from the Spirit’s interior work in the believer. -/
theorem the_good_moral_prohibition_of_coveting_can_accuse_even_as_gospel_instruction_when_healing_grace_is_absent
    {P R : Type}
    (hearer believer : P)
    (coveting : R)
    (bound fulfills violates : P → R → Prop)
    (grace justified : P → Prop)
    (good moral ceremonial evangelicalTeaching : R → Prop)
    (precept : good coveting)
    (obligation : bound hearer coveting)
    (unaided : ¬ grace hearer)
    (required : ∀ p, fulfills p coveting → grace p)
    (failure : ∀ p, bound p coveting → ¬ fulfills p coveting → violates p coveting)
    (matter : moral coveting)
    (distinction : ∀ r, moral r → ¬ ceremonial r)
    (gospel : evangelicalTeaching coveting)
    (inward : grace believer)
    (efficacy : ∀ p, grace p → justified p) :
    (evangelicalTeaching coveting ∧ good coveting ∧ violates hearer coveting ∧ ¬ ceremonial coveting) ∧ (grace believer ∧ justified believer) ∧ ¬ (∀ p r, bound p r → evangelicalTeaching r → grace p) := by
  have letter := Lombard.the_law_against_coveting_is_a_moral_instance_of_the_killing_letter_even_without_a_ceremonial_command hearer coveting bound fulfills violates grace good moral ceremonial precept obligation unaided required failure matter distinction
  exact ⟨⟨gospel,letter.1.1,letter.1.2.2,distinction coveting letter.1.2.1⟩,⟨inward,efficacy believer inward⟩,fun all => unaided (all hearer coveting obligation gospel)⟩

end Aquinas.TheGiftWrittenOnTheHeartAndTheLetterOfTheGospel
