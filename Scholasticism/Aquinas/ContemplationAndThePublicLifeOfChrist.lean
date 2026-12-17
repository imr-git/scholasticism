import Scholasticism.Aquinas.ThePhysicalDescriptionOfAbstinenceItsMoralMeasureAndTheConnectionOfVirtuesDisputed
import Scholasticism.Aquinas.ReligiousCommunitiesAndEnds
import Scholasticism.Aquinas.TheRealDoveAndTheVoiceOfTheFather

namespace Aquinas.ContemplationAndThePublicLifeOfChrist

/-- III.40.1, arg. 1. The objection cites the Chaldeans in Daniel 2 and the alternative of beast or god in Aristotle, Politics I. It relies on an exclusive sign of divinity to infer that life among others cannot manifest it. -/
theorem a_convention_associating_divinity_with_solitude_would_rule_out_a_public_manifestation_only_if_it_were_exclusive
    {L : Type}
    (publicLife : L)
    (exhibitsDivinity solitary : L → Prop)
    (association : ∀ l, exhibitsDivinity l → solitary l)
    (social : ¬ solitary publicLife) :
    ¬ exhibitsDivinity publicLife := fun shown => social (association _ shown)

/-- III.40.1, ad 1. Human company exhibits a genuinely human manner of life. Aquinas understands the preaching, miracles and just conduct performed there as signs disclosing divinity. An audience accessible in the first way can thus receive a declaration in the second. -/
theorem human_conversation_can_make_the_witnesses_of_teaching_and_signs_available
    {P : Type}
    (audience : P)
    (accessible seesSigns learns : P → Prop)
    (company : accessible audience)
    (publicActs : ∀ p, accessible p → seesSigns p)
    (evidence : ∀ p, seesSigns p → learns p) :
    accessible audience ∧ learns audience := ⟨company,evidence _ (publicActs _ company)⟩

/-- III.40.1, arg. 2. The objection cites contemplation’s superiority and the suitability of solitude. The proof identifies a missing comparison by giving two rankings which agree on contemplation above bodily occupations yet reverse its order relative to teaching. -/
theorem the_superiority_of_contemplation_over_bodily_activity_cannot_by_itself_rank_teaching_from_contemplation
    {R : Type}
    (rankContemplation rankBodily rankTeaching : R → Nat)
    (first second : R)
    (shared : rankBodily first < rankContemplation first ∧ rankBodily second < rankContemplation second)
    (rankingOne : rankTeaching first < rankContemplation first)
    (rankingTwo : rankContemplation second < rankTeaching second) :
    (∃ r, rankBodily r < rankContemplation r ∧ rankTeaching r < rankContemplation r) ∧ ¬ (∀ r, rankBodily r < rankContemplation r → rankTeaching r < rankContemplation r) := ⟨⟨first,shared.1,rankingOne⟩,fun all => Nat.lt_asymm rankingTwo (all _ shared.2)⟩

/-- III.40.1, ad 2. The reply expressly recalls the Secunda Secundae. Teaching from abundant contemplation keeps the interior act and adds its communication to a neighbor. The proved distinction permits Aquinas to apply his criterion of comparative excellence to this kind of public life. -/
theorem imparting_contemplated_truth_to_others_retains_contemplation_and_adds_the_public_work_of_teaching
    {A : Type}
    (solitary teacher : A)
    (contemplates communicates ranksAboveSolitary : A → Prop)
    (silence : contemplates solitary ∧ ¬ communicates solitary)
    (publicWork : contemplates teacher ∧ communicates teacher)
    (comparison : ∀ a, contemplates a → communicates a → ranksAboveSolitary a) :
    ((∃ a, contemplates a ∧ communicates a) ∧ ¬ (∀ a, contemplates a → communicates a)) ∧ ranksAboveSolitary teacher := ⟨Aquinas.ReligiousCommunitiesAndEnds.sharing_the_fruit_of_contemplation_adds_an_act_for_the_neighbor contemplates communicates solitary teacher silence publicWork,comparison _ publicWork.1 publicWork.2⟩

/-- III.40.1, arg. 3. The argument takes a retreat from the crowds and extends it to the whole life through a uniformity premise. Remigius’s reception of Matthew offers places of retreat, whereas the inference to every occasion requires an additional rule. -/
theorem an_occasional_retreat_implies_a_wholly_solitary_life_under_the_assumption_that_the_same_conduct_is_best_on_every_occasion
    {T : Type}
    (retreat : T)
    (solitary : T → Prop)
    (event : solitary retreat)
    (uniformity : ∀ s t, solitary s → solitary t) :
    ∀ t, solitary t := fun t => uniformity retreat t event

/-- III.40.1, ad 3. Aquinas relates withdrawal to rest in Mark 6, prayer in Luke 6 and freedom from display in the interpretation of Matthew 5. The argument allows times with different purposes in one teaching life. -/
theorem withdrawal_for_rest_or_prayer_can_coexist_with_public_communication_at_another_time
    {T : Type}
    (mountain lesson : T)
    (prayer publicTeaching : T → Prop)
    (retreat : prayer mountain ∧ ¬ publicTeaching mountain)
    (teaching : publicTeaching lesson) :
    (∃ t, prayer t ∧ ¬ publicTeaching t) ∧ (∃ t, publicTeaching t) ∧ mountain ≠ lesson := ⟨⟨mountain,retreat⟩,⟨lesson,teaching⟩,fun eq => retreat.2 (eq ▸ teaching)⟩

/-- III.40.1, s. c.. Baruch 3:38 supplies, in the article’s Christological reading, an instance of life with others. An actual instance excludes complete seclusion. The application to Christ is a stated exegetical premise. -/
theorem baruchs_witness_to_living_among_people_excludes_an_entirely_solitary_life_on_the_articles_christological_reading
    {T : Type}
    (earthly : T)
    (withPeople : T → Prop)
    (baruch : withPeople earthly) :
    (∃ t, withPeople t) ∧ ¬ (∀ t, ¬ withPeople t) := ⟨⟨earthly,baruch⟩,fun all => all earthly baruch⟩

/-- III.40.2, arg. 1. The objection reads John’s austerity as exemplary and argues from the superior preaching of Christ. The inferred uniform practice requires that superior preaching carry every such exterior practice over. -/
theorem johns_austerity_supplies_a_rule_for_christ_only_if_more_perfect_teaching_requires_at_least_the_same_external_practice
    {P : Type}
    (john christ : P)
    (austere : P → Prop)
    (superiorTeaching : P → P → Prop)
    (matthew : austere john)
    (greater : superiorTeaching christ john)
    (carryOver : ∀ p q, superiorTeaching p q → austere q → austere p) :
    austere christ := carryOver _ _ greater matthew

/-- III.40.2, ad 1. The reply cites Romans 14 and Augustine on the direction of appetite. The earlier treatment of abstinence shows why mere reduction of food does not constitute the virtue. With exemplary moderation at the common table, neither external reduction nor uniform imitation of John is a sufficient account. -/
theorem pauls_distinction_between_the_kingdom_and_food_allows_exemplary_virtue_to_be_shown_at_a_common_table
    {A : Type}
    (restrained commonMeal : A)
    (reduces suitsNeed virtuous exemplifies : A → Prop)
    (external : reduces restrained)
    (lackingMeasure : ¬ suitsNeed restrained)
    (rule : ∀ a, virtuous a → suitsNeed a)
    (normal : ¬ reduces commonMeal)
    (charity : exemplifies commonMeal) :
    ¬ (∀ a, reduces a → virtuous a) ∧ ¬ (∀ a, exemplifies a → reduces a) := ⟨Aquinas.ThePhysicalDescriptionOfAbstinenceItsMoralMeasureAndTheConnectionOfVirtuesDisputed.pauls_exclusion_of_food_as_the_measure_of_the_kingdom_excludes_a_purely_material_criterion_of_virtue reduces suitsNeed virtuous restrained external lackingMeasure rule,fun all => normal (all _ charity)⟩

/-- III.40.2, arg. 2. The objector moves from abstinence as ordered toward continence and the obligation of continence to the obligation of a specific austerity. The selected argument makes explicit the required necessity of the means. -/
theorem an_appointed_remedy_for_continence_becomes_a_universal_obligation_only_if_it_is_necessary_for_its_end
    {P : Type}
    (disciple : P)
    (requiredContinence requiredAusterity : P → Prop)
    (goal : requiredContinence disciple)
    (necessity : ∀ p, requiredContinence p → requiredAusterity p) :
    requiredAusterity disciple := necessity _ goal

/-- III.40.2, ad 2. The reply contrasts those helped by abstinence with the efficacy of Christ’s divine power. The nonfasting disciples of Matthew 9 supply the case according to Aquinas and Bede. The account grants the usual means without inferring a universal necessity. -/
theorem an_alternative_source_of_self_control_prevents_treating_abstinence_as_its_only_means
    {P : Type}
    (disciple : P)
    (fasting strengthened continent : P → Prop)
    (gospel : ¬ fasting disciple)
    (gift : strengthened disciple)
    (effect : ∀ p, strengthened p → continent p) :
    (continent disciple ∧ ¬ fasting disciple) ∧ ¬ (∀ p, continent p → fasting p) := by
  have c := effect disciple gift
  exact ⟨⟨c,gospel⟩,fun all => gospel (all disciple c)⟩

/-- III.40.2, arg. 3. The objection compares the return from the desert with the unfinished tower in Luke 14. The unfavorable comparison depends on taking the initial fast to lay down a continuing commitment. -/
theorem returning_to_common_meals_counts_as_an_abandoned_fast_if_a_temporary_practice_is_assumed_to_be_a_permanent_undertaking
    {T : Type}
    (desert table : T)
    (fasts : T → Prop)
    (initial : fasts desert)
    (later : ¬ fasts table) :
    (∃ t, fasts t) ∧ ¬ (∀ s t, fasts s → fasts t) := ⟨⟨desert,initial⟩,fun persists => later (persists desert table initial)⟩

/-- III.40.2, ad 3. The reply compares the length of the fast with Moses and Elijah and explains its exemplary purpose. The public return is the second phase of a life that communicates what was contemplated. The model proves completion from the order and the achievement of the two distinct offices. -/
theorem the_prior_desert_fast_and_later_table_fellowship_can_complete_successive_parts_of_one_teaching_life
    {T : Type}
    (retreat table : T)
    (earlier : T → T → Prop)
    (prepared communicates : T → Prop)
    (completed : T → T → Prop)
    (orderOfLife : earlier retreat table)
    (desert : prepared retreat)
    (publicMeal : communicates table)
    (vocation : ∀ s t, completed s t ↔ earlier s t ∧ prepared s ∧ communicates t) :
    completed retreat table := (vocation _ _).mpr ⟨orderOfLife,desert,publicMeal⟩

/-- III.40.2, s. c.. Matthew 11 contrasts the Son of Man’s participation in common meals with John’s reported practice. Augustine reads the contrast against ordinary custom. A public meal gives an instance of eating and drinking and defeats a universal denial. -/
theorem matthews_description_of_the_son_of_man_eating_and_drinking_supplies_a_public_counterexample_to_permanent_abstention
    {T : Type}
    (occasion : T)
    (eats drinks : T → Prop)
    (contrast : eats occasion ∧ drinks occasion) :
    (∃ t, eats t ∧ drinks t) ∧ ¬ (∀ t, ¬ eats t) := ⟨⟨occasion,contrast⟩,fun all => all _ contrast.1⟩

end Aquinas.ContemplationAndThePublicLifeOfChrist
