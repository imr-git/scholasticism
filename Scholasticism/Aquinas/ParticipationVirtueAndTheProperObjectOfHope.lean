import Scholasticism.Aquinas.FullnessOfGrace

namespace Aquinas.ParticipationVirtueAndTheProperObjectOfHope

/-- III.7.1, arg. 1. Second Peter 1 describes grace as participation. Its absence in the human soul follows from the Word’s natural divinity only if that same natural divinity excludes participation on the part of his soul. -/
theorem the_objection_from_natural_divinity_transfers_the_denial_of_participation_from_the_word_to_his_soul
    (divineByNature soulParticipates soulHasGrace : Prop)
    (divinity : divineByNature)
    (participation : soulHasGrace → soulParticipates)
    (transfer : divineByNature → ¬ soulParticipates) :
    ¬ soulHasGrace := fun h => transfer divinity (participation h)

/-- III.7.1, arg. 2. The objection takes grace as necessary for good action or for obtaining life. Natural sonship and the Word’s agency address the proposed needs considered on the divine side. -/
theorem the_inheritance_as_son_and_power_as_word_exhaust_two_claimed_needs_for_grace_only_under_a_sufficiency_premise
    (needsMore lacksPower lacksInheritance : Prop)
    (division : needsMore → lacksPower ∨ lacksInheritance)
    (word : ¬ lacksPower)
    (son : ¬ lacksInheritance) :
    ¬ needsMore := fun h => (division h).elim word son

/-- III.7.1, arg. 3. The analogy supposes that only the principal possesses the habit through which an instrument acts. It excludes a habit from the humanity only if the rule covers rational instruments. -/
theorem locating_all_habits_in_the_principal_agent_would_exclude_a_habit_in_every_instrument
    {K : Type}
    (humanity : K)
    (instrument principal bearsHabit : K → Prop)
    (damascene : instrument humanity)
    (division : ∀ x, instrument x → ¬ principal x)
    (seats : ∀ x, bearsHabit x → principal x) :
    ¬ bearsHabit humanity := fun h => division _ damascene (seats _ h)

/-- III.7.1, s. c.. The Christological interpretation of Isaiah 11 and the doctrine of the Spirit’s presence through habitual grace are separate premises. -/
theorem isaiahs_resting_spirit_implies_habitual_grace_on_the_assumed_rule_for_presence_in_a_human_subject
    {P : Type}
    (christ : P)
    (human restsOn hasHabit : P → Prop)
    (incarnate : human christ)
    (isaiah : restsOn christ)
    (indwelling : ∀ p, human p → restsOn p → hasHabit p) :
    ∃ p, human p ∧ restsOn p ∧ hasHabit p := ⟨christ,incarnate,isaiah,indwelling _ incarnate isaiah⟩

/-- III.7.1, ad 1. The distinction of natures is retained after union. The human soul attains divine life without possessing it by essence. Thus the essential predicate of the person cannot be transferred without qualification to each constituent. -/
theorem natural_divinity_of_the_person_and_participation_of_the_soul_can_be_jointly_true
    {X : Type}
    (word soul : X)
    (divineByNature attainsDivine participates : X → Prop)
    (person : divineByNature word)
    (created : ¬ divineByNature soul)
    (elevation : attainsDivine soul)
    (alternatives : ∀ x, attainsDivine x → divineByNature x ∨ participates x) :
    divineByNature word ∧ participates soul ∧ word ≠ soul := ⟨person,(alternatives _ elevation).resolve_left created,fun e => created (e ▸ person)⟩

/-- III.7.1, ad 3. The reply distinguishes an inanimate instrument from Christ’s rationally animated humanity. Acting and being moved coincide; the perfection of the proper human action calls for its own disposition. -/
theorem a_rational_instrument_can_receive_motion_and_act_through_its_own_elevated_power
    {K : Type}
    (humanity : K)
    (moved rational actsOfItsOwn perfectAction needsHabit : K → Prop)
    (motion : moved humanity)
    (soul : rational humanity)
    (cooperation : ∀ x, rational x → moved x → actsOfItsOwn x)
    (excellence : perfectAction humanity)
    (disposition : ∀ x, actsOfItsOwn x → perfectAction x → needsHabit x) :
    moved humanity ∧ actsOfItsOwn humanity ∧ needsHabit humanity := by
  have act := cooperation _ soul motion
  exact ⟨motion,act,disposition _ act excellence⟩

/-- III.7.2, arg. 1. The reading of 2 Corinthians 12 gives grace universal reach in the domain of right action. Excluding derivative virtues requires the additional thesis that every sufficient principle operates without intermediaries. -/
theorem graces_sufficiency_for_every_right_act_excludes_virtue_only_if_sufficiency_excludes_subordinate_causes
    {A : Type}
    (right fromGrace viaVirtue : A → Prop)
    (paul : ∀ a, right a → fromGrace a)
    (immediate : ∀ a, fromGrace a → ¬ viaVirtue a) :
    ¬ (∃ a, right a ∧ viaVirtue a) := fun ⟨a,good,v⟩ => immediate a (paul a good) v

/-- III.7.2, arg. 2. The objection takes the Aristotelian distinction as a division into mutually exclusive kinds. The presence of heroic virtue would then rule out virtue under the generic name. -/
theorem an_exclusive_division_between_heroic_habit_and_virtue_would_remove_virtue_where_heroic_habit_is_present
    {H : Type}
    (habit : H)
    (heroic virtue : H → Prop)
    (christ : heroic habit)
    (exclusivity : ∀ h, heroic h → ¬ virtue h) :
    ¬ (heroic habit ∧ virtue habit) := fun h => exclusivity _ christ h.2

/-- III.7.2, ad 2. A disposition can order the power excellently to the good and exceed what is common. Under the generic account proposed by the reply, the higher mode is still a virtue. -/
theorem a_heroic_mode_of_virtue_can_exceed_the_usual_mode_while_preserving_the_generic_definition
    {H : Type}
    (heroicHabit : H)
    (directsToGood excellent ordinary virtue : H → Prop)
    (excellence : excellent heroicHabit)
    (directs : ∀ h, excellent h → directsToGood h)
    (definitionOfVirtue : ∀ h, directsToGood h → virtue h)
    (elevation : ¬ ordinary heroicHabit) :
    virtue heroicHabit ∧ ¬ (∀ h, virtue h → ordinary h) := by
  have v := definitionOfVirtue _ (directs _ excellence)
  exact ⟨v,fun all => elevation (all _ v)⟩

/-- III.7.2, arg. 3. The objection imputes required possessions to liberality or disorderly desire to temperance. If the matter were absent and always required, the connection of virtues would make the defect general. -/
theorem an_incompatible_member_would_exclude_the_connected_virtues_on_the_objections_account_of_their_matter
    {V : Type}
    (temperance : V)
    (possesses : V → Prop)
    (disorder connectedSet : Prop)
    (allTogether : connectedSet → ∀ v, possesses v)
    (allegedMatter : possesses temperance → disorder)
    (clear : ¬ disorder) :
    ¬ connectedSet := fun all => clear (allegedMatter (allTogether all temperance))

/-- III.7.2, ad 3. The reply differentiates the person who resists disordered desire from the person whose desires are well ordered. Both can abstain; the latter exhibits the more perfect disposition. -/
theorem absence_of_disordered_desire_excludes_continence_in_aristotles_narrow_sense_without_excluding_temperance
    {P : Type}
    (christ : P)
    (ordered disordered abstains temperate continent : P → Prop)
    (appetite : ordered christ ∧ ¬ disordered christ)
    (conduct : abstains christ)
    (perfection : ∀ p, ordered p → abstains p → temperate p)
    (resistance : ∀ p, continent p → disordered p) :
    temperate christ ∧ ¬ continent christ := ⟨perfection _ appetite.1 conduct,fun c => appetite.2 (resistance _ c)⟩

/-- III.7.2, s. c.. The gloss reads Psalm 1:2 of Christ as full of every good in himself. The conclusion concerns virtuous qualities once each is classified under goods of mind. -/
theorem the_gloss_on_psalm_one_supplies_completeness_and_the_definition_brings_virtues_under_its_scope
    {Q : Type}
    (goodOfMind virtue possesses : Q → Prop)
    (psalm : ∀ q, goodOfMind q → possesses q)
    (definitionOfVirtue : ∀ q, virtue q → goodOfMind q) :
    ∀ q, virtue q → possesses q := fun q h => psalm _ (definitionOfVirtue q h)

/-- III.7.3, arg. 1. The greater nobility of faith’s object establishes a ranking. It does not itself license passing from Christ’s possession of a lower habit to possession of every higher one. -/
theorem ranking_faith_above_temperance_implies_its_presence_only_under_an_upward_closure_rule
    {V : Type}
    (temperance faith : V)
    (higher : V → V → Prop)
    (possesses : V → Prop)
    (moral : possesses temperance)
    (ranking : higher faith temperance)
    (closure : ∀ v w, higher v w → possesses w → possesses v) :
    possesses faith := closure _ _ ranking moral

/-- III.7.3, arg. 2. Acts 1 connects doing and teaching; Hebrews 12 calls Christ the initiator and perfecter of faith. To infer possession of that habit the objection joins institution to teaching and teaching to identical exercise. -/
theorem the_example_of_doing_and_teaching_requires_equating_teaching_faith_with_having_the_same_habit
    {V : Type}
    (faith : V)
    (authors teaches exemplifies holds : V → Prop)
    (hebrews : authors faith)
    (instruction : ∀ v, authors v → teaches v)
    (acts : ∀ v, teaches v → exemplifies v)
    (identityOfMode : ∀ v, exemplifies v → holds v) :
    holds faith := identityOfMode _ (acts _ (instruction _ hebrews))

/-- III.7.3, arg. 3. Romans 1 is glossed as a passage from faith of words to faith of things seen. If the latter uses faith in its strict sense, its presence among the blessed excludes imperfection as a universal feature of that same habit. -/
theorem using_faith_univocally_in_the_gloss_on_romans_would_remove_the_objection_from_imperfection
    {P : Type}
    (blessed : P)
    (calledFaith strictFaith deficient : P → Prop)
    (gloss : calledFaith blessed)
    (univocal : ∀ p, calledFaith p → strictFaith p)
    (beatitude : ¬ deficient blessed) :
    strictFaith blessed ∧ ¬ (∀ p, strictFaith p → deficient p) := ⟨univocal _ gloss,fun all => beatitude (all _ (univocal _ gloss))⟩

/-- III.7.3, s. c.. Peter’s confession in John 21 is read to entail that the relevant objects are manifest to Christ. Hebrews 11 restricts faith to things not manifest. Their conjunction excludes assent by faith concerning any such object. -/
theorem peters_confession_excludes_faith_in_the_respect_in_which_hebrews_requires_an_unseen_object
    {O : Type}
    (known manifest believed : O → Prop)
    (peter : ∀ x, known x)
    (interpretation : ∀ x, known x → manifest x)
    (hebrews : ∀ x, believed x → ¬ manifest x) :
    ¬ (∃ x, believed x) := fun ⟨x,h⟩ => hebrews _ h (interpretation _ (peter x))

/-- III.7.3, ad 1. Faith has a nobler object than a moral virtue while requiring nonvision. Comparing objects cannot override the restriction that excludes faith in the presence of vision. -/
theorem a_nobler_object_and_an_imperfect_mode_of_attaining_it_are_independent_criteria_for_possessing_a_habit
    {V : Type}
    (faith moral : V)
    (nobler : V → V → Prop)
    (possessed requiresNonvision : V → Prop)
    (vision : Prop)
    (rank : nobler faith moral)
    (lesser : possessed moral)
    (specific : requiresNonvision faith)
    (incompatibility : ∀ v, requiresNonvision v → vision → ¬ possessed v)
    (fullVision : vision) :
    nobler faith moral ∧ possessed moral ∧ ¬ possessed faith := ⟨rank,lesser,incompatibility _ specific fullVision⟩

/-- III.7.4, arg. 1. The first-person psalm supplies an act of expectation in God. The objection needs that expectation to be the act proper to the theological habit. -/
theorem the_psalm_attributed_to_christ_requires_a_specific_reading_of_hoping_in_god_to_establish_the_virtue
    {A : Type}
    (saying : A)
    (expectsFromGod properAct : A → Prop)
    (hasHope : Prop)
    (psalm : expectsFromGod saying)
    (reading : ∀ a, expectsFromGod a → properAct a)
    (habit : (∃ a, properAct a) → hasHope) :
    hasHope := habit ⟨saying,reading _ psalm⟩

/-- III.7.4, arg. 2. The anticipated glory of the body has a connection with beatitude. The objection treats any such related good as sufficient to specify the virtue. -/
theorem expecting_glory_of_the_body_establishes_theological_hope_only_if_every_good_related_to_beatitude_is_its_principal_object
    {O : Type}
    (bodyGlory : O)
    (expected related specifies : O → Prop)
    (future : expected bodyGlory)
    (glory : related bodyGlory)
    (objectRule : ∀ x, expected x → related x → specifies x) :
    ∃ x, expected x ∧ specifies x := ⟨bodyGlory,future,objectRule _ future glory⟩

/-- III.7.4, arg. 3. The future building up of the Church can be expected as a perfection pertaining to Christ under some relation. The initial inference does not yet settle whose perfection is being acquired. -/
theorem ephesians_four_supplies_a_future_good_of_christs_body_from_which_the_objection_infers_an_expectation
    {O : Type}
    (buildingUp : O)
    (future pertains expected : O → Prop)
    (ephesians : future buildingUp ∧ pertains buildingUp)
    (rule : ∀ x, future x → pertains x → expected x) :
    ∃ x, future x ∧ expected x := ⟨buildingUp,ephesians.1,rule _ ephesians.1 ephesians.2⟩

/-- III.7.4, s. c.. Romans 8 excludes hope in what is already possessed. In this application vision is fruition of the principal good; general knowledge of a future event gives no such conclusion. -/
theorem the_principal_good_seen_and_enjoyed_cannot_at_the_same_time_be_the_good_sought_through_theological_hope
    {P O : Type}
    (christ : P)
    (god : O)
    (hopes possesses enjoys : P → O → Prop)
    (fruition : enjoys christ god)
    (possession : ∀ p x, enjoys p x → possesses p x)
    (romans : ∀ p x, hopes p x → ¬ possesses p x) :
    ¬ hopes christ god := Aquinas.MoralVirtuesInGlory.attainment_of_the_hoped_for_end_terminates_hope hopes possesses enjoys christ god fruition possession romans

/-- III.7.4, ad 3. The believer is the recipient in the building up of the Church. Proper theological hope requires a good awaited as the one hoping’s own possession. -/
theorem conversion_can_extend_christs_perfection_to_a_member_without_supplying_a_good_that_christ_lacks
    {P G : Type}
    (christ member : P)
    (good : G)
    (has expectedAsOwn : P → G → Prop)
    (shares : P → P → G → Prop)
    (fullness : has christ good)
    (communication : shares christ member good)
    (participation : ∀ p q g, shares p q g → has q g)
    (expectancy : ∀ p g, expectedAsOwn p g → ¬ has p g) :
    has member good ∧ ¬ expectedAsOwn christ good := ⟨participation _ _ _ communication,fun h => expectancy _ _ h fullness⟩

end Aquinas.ParticipationVirtueAndTheProperObjectOfHope
