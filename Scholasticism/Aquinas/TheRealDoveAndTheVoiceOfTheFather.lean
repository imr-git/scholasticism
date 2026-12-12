import Scholasticism.Aquinas.TheOpenedHeavensAndTheDescentOfTheVisibleSign

namespace Aquinas.TheRealDoveAndTheVoiceOfTheFather

/-- III.39.7, arg. 1. The first objection construes the comparison in Luke 3:22 as stating that the object perceived was mere appearance. Only with this added rule does the Gospel wording exclude an actual bird. -/
theorem the_comparison_to_a_dove_excludes_a_real_bird_only_if_comparison_entails_a_merely_apparent_object
    {S : Type}
    (sign : S)
    (comparedToDove mereAppearance realBird : S → Prop)
    (luke : comparedToDove sign)
    (construal : ∀ s, comparedToDove s → mereAppearance s)
    (exclusion : ∀ s, mereAppearance s → ¬ realBird s) :
    ¬ realBird sign := exclusion _ (construal _ luke)

/-- III.39.7, ad 1. Aquinas reads the comparison as distinguishing the visible form from the Spirit’s substance. A real creature serving as a sign satisfies this reading while giving a counterexample to the claim that a difference of form means the creature itself is unreal. -/
theorem the_bird_may_be_real_although_the_appearance_is_other_than_the_spirits_own_substance
    {S : Type}
    (dove : S)
    (realCreature ownSubstance : S → Prop)
    (realBody : realCreature dove)
    (other : ¬ ownSubstance dove) :
    (realCreature dove ∧ ¬ ownSubstance dove) ∧ ¬ (∀ s, ¬ ownSubstance s → ¬ realCreature s) := ⟨⟨realBody,other⟩,fun all => all _ other realBody⟩

/-- III.39.7, arg. 2. The alternative of a mere likeness makes the actual bird idle only if the likeness supplies every intended meaning and reality contributes no further purpose. The reply contests this adequacy. -/
theorem the_argument_from_economy_requires_equivalence_of_every_intended_signification
    {S M : Type}
    (bird likeness : S)
    (intended : M → Prop)
    (signifies : S → M → Prop)
    (dispensable : S → Prop)
    (adequacy : ∀ x, intended x → signifies likeness x)
    (sufficiency : (∀ x, intended x → signifies likeness x) → dispensable bird)
    (economy : ¬ dispensable bird) :
    False := economy (sufficiency adequacy)

/-- III.39.7, ad 2. Aquinas ascribes an additional meaning to the reality of the bird itself, namely the truth of the Spirit and the effects signified. Under that interpretation a mere appearance does not supply every intended meaning. -/
theorem a_real_bird_contributes_a_signification_that_a_mere_appearance_would_lack
    {S M : Type}
    (dove phantom : S)
    (truth : M)
    (intended : M → Prop)
    (denotes : S → M → Prop)
    (realCreature : S → Prop)
    (included : intended truth)
    (actual : realCreature dove)
    (apparition : ¬ realCreature phantom)
    (signification : ∀ s, denotes s truth ↔ realCreature s) :
    (denotes dove truth ∧ ¬ denotes phantom truth) ∧ ¬ (∀ x, intended x → denotes phantom x) := by
  have loses : ¬ denotes phantom truth := fun h => apparition ((signification _).mp h)
  exact ⟨⟨(signification _).mpr actual,loses⟩,fun all => loses (all _ included)⟩

/-- III.39.7, arg. 3. The objection moves from properties revealing what a bird is to the exclusion of spiritual effects. The crucial premise permits the properties to signify in only one order. -/
theorem the_natural_meaning_of_an_animals_properties_excludes_a_spiritual_meaning_only_if_their_reference_is_exclusive
    {P : Type}
    (feature : P)
    (indicatesBird signifiesGift : P → Prop)
    (natural : indicatesBird feature)
    (exclusive : ∀ p, indicatesBird p → ¬ signifiesGift p) :
    ¬ signifiesGift feature := exclusive _ natural

/-- III.39.7, ad 3. For Aquinas the very feature disclosing the bird’s nature can supply the point of comparison for a spiritual effect. The proof exhibits one property doing both kinds of work when the resemblance is given. -/
theorem a_natural_property_can_ground_the_transfer_of_a_sign_to_a_spiritual_effect
    {P E : Type}
    (feature : P)
    (gift : E)
    (disclosesBird : P → Prop)
    (resembles signifies : P → E → Prop)
    (natural : disclosesBird feature)
    (likeness : resembles feature gift)
    (comparison : ∀ p e, disclosesBird p → resembles p e → signifies p e) :
    (disclosesBird feature ∧ signifies feature gift) ∧ ¬ (∀ p, disclosesBird p → ¬ signifies p gift) := by
  have meaning := comparison feature gift natural likeness
  exact ⟨⟨natural,meaning⟩,fun all => all _ natural meaning⟩

/-- III.39.7, s. c.. Augustine, On Christian Combat, confesses the reality of each body. The common affirmation precludes treating the dove as an illusory object while preserving the reality of Christ’s flesh. Personal assumption is a separate predicate. -/
theorem augustines_affirmation_of_two_real_bodies_excludes_a_disparity_in_their_bodily_reality
    {S : Type}
    (flesh dove : S)
    (bodilyReal : S → Prop)
    (augustine : bodilyReal flesh ∧ bodilyReal dove) :
    bodilyReal dove ∧ ¬ (bodilyReal flesh ∧ ¬ bodilyReal dove) := ⟨augustine.2,fun split => split.2 augustine.2⟩

/-- III.39.8, arg. 1. The objection generalizes from the Son and Spirit to all sensible manifestations, then combines the generalization with the acknowledged exclusion of a mission of the Father. -/
theorem denial_of_mission_to_the_father_would_exclude_appearance_if_every_appearance_implied_mission
    {P : Type}
    (father : P)
    (appears sent : P → Prop)
    (noMission : ¬ sent father)
    (generalization : ∀ p, appears p → sent p) :
    ¬ appears father := fun seen => noMission (generalization _ seen)

/-- III.39.8, ad 1. The reply adds origin from a sender to the conditions of a visible mission. Lombard I.15 had likewise separated being made known from being sent. Applying that condition rules out a mission of the Father, even when a sensible sign makes him known. -/
theorem the_fathers_manifestation_without_origin_from_another_excludes_the_identification_of_every_visible_appearance_with_mission
    {P : Type}
    (father : P)
    (appears fromAnother sent : P → Prop)
    (voice : appears father)
    (underived : ¬ fromAnother father)
    (authority : ∀ p, sent p → fromAnother p) :
    (∃ p, appears p ∧ ¬ sent p) ∧ ¬ (∀ p, appears p → sent p) := by
  have witness := Lombard.being_made_known_is_insufficient_to_call_the_father_sent father appears fromAnother sent voice underived authority
  obtain ⟨p,shown,unsent⟩ := witness
  exact ⟨⟨p,shown,unsent⟩,fun all => unsent (all p shown)⟩

/-- III.39.8, arg. 2. The objection moves from the voice signifying a word to a restriction on which person it can manifest. As the reply observes, speech can also disclose its speaker. -/
theorem the_voice_would_exclude_the_father_if_it_could_manifest_only_the_one_who_is_the_word
    {P : Type}
    (father : P)
    (isWord voiced : P → Prop)
    (distinction : ¬ isWord father)
    (restricted : ∀ p, voiced p → isWord p) :
    ¬ voiced father := fun shown => distinction (restricted _ shown)

/-- III.39.8, ad 2. Fulgentius distinguishes the work jointly accomplished by the three from the special personal reference of each sign. Given that the Son participates in forming the voice and that its speaker is the Father alone, the rule identifying formation with speaking fails. -/
theorem joint_formation_of_the_voice_and_its_personal_reference_to_the_father_have_distinct_extensions
    {P S : Type}
    (father son spirit : P)
    (voice : S)
    (makes speaks : P → S → Prop)
    (work : makes father voice ∧ makes son voice ∧ makes spirit voice)
    (speaker : ∀ p, speaks p voice ↔ p = father)
    (distinct : son ≠ father) :
    (speaks father voice ∧ makes son voice ∧ ¬ speaks son voice) ∧ ¬ (∀ p, makes p voice → speaks p voice) := by
  have silent : ¬ speaks son voice := fun h => distinct ((speaker _).mp h)
  exact ⟨⟨(speaker _).mpr rfl,work.2.1,silent⟩,fun all => silent (all son work.2.1)⟩

/-- III.39.8, arg. 3. The objection accepts natural filiation from conception, then prefers testimony at the Nativity. The formal case tests the hidden historical premise that a later opening of the public ministry is too late to bear witness. -/
theorem a_filiation_prior_to_baptism_demands_an_earlier_public_voice_only_under_a_rule_synchronizing_filiation_and_witness
    {T : Type}
    (birth jordan : T)
    (alreadySon publicTestimony : T → Prop)
    (earlier : alreadySon birth)
    (later : jordan ≠ birth)
    (synchronization : ∀ t, alreadySon birth → publicTestimony t → t = birth) :
    ¬ publicTestimony jordan := fun testimony => later (synchronization _ earlier testimony)

/-- III.39.8, ad 3. Aquinas distinguishes the timing of public testimony from the beginning of sonship and invokes Romans 8 on conformity to the Son. The theorem uses the article’s prior natural filiation as a premise and derives the exemplar role together with the public purpose of the testimony. -/
theorem the_voice_at_the_beginning_of_public_teaching_can_manifest_prior_sonship_and_supply_the_pattern_for_adopted_children
    {P : Type}
    (son : P)
    (naturalSon declared exemplar publicTeacher lendsCredence : P → Prop)
    (prior : naturalSon son)
    (voice : declared son)
    (exemplarRule : ∀ p, naturalSon p → declared p → exemplar p)
    (ministry : publicTeacher son)
    (witnessRule : ∀ p, declared p → publicTeacher p → lendsCredence p) :
    exemplar son ∧ lendsCredence son := ⟨Aquinas.Tertia.an_exemplar_of_adoption_can_manifest_the_prior_natural_sonship P son naturalSon declared exemplar prior voice exemplarRule,witnessRule son voice ministry⟩

/-- III.39.8, s. c.. In Matthew 3:17 the voice from heaven identifies the Son in the third person and expresses love and pleasure. Treating its utterance as testimony yields an identified recipient of the declaration, independently of a claim that sonship begins there. -/
theorem matthews_voice_identifies_the_son_and_attests_the_fathers_love_and_pleasure
    {P : Type}
    (christ : P)
    (identifiedAsSon beloved pleasing : P → Prop)
    (matthew : identifiedAsSon christ ∧ beloved christ ∧ pleasing christ) :
    ∃ p, identifiedAsSon p ∧ beloved p ∧ pleasing p := ⟨christ,matthew⟩

end Aquinas.TheRealDoveAndTheVoiceOfTheFather
