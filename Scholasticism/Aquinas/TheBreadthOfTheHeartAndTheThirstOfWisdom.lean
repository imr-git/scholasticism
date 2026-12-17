import Scholasticism.Aquinas.MoralDelightEffects
import Scholasticism.Lombard.EndsOfLoveArguments

namespace Aquinas.TheBreadthOfTheHeartAndTheThirstOfWisdom

/-- I-II.33.1 co. The two applications of breadth follow through
different powers. Neither entails a measurable change in bodily width. -/
theorem recognizing_attainment_and_welcoming_it_can_enlarge_affection_with_bodily_width_fixed
    {P : Type} (p : P) (glad recognizes welcomes inwardGood inwardWelcome : P → Prop)
    (before after : P → Nat) (fixed : before p = after p)
    (twoPowers : ∀ x, glad x → recognizes x ∧ welcomes x)
    (knowledge : ∀ x, recognizes x → inwardGood x)
    (reception : ∀ x, welcomes x → inwardWelcome x) (joy : glad p) :
    (inwardGood p ∧ inwardWelcome p) ∧ ¬ (before p < after p) := by
  have both := MoralDelightEffects.enlargement_of_heart_by_attainment
    glad recognizes welcomes inwardGood inwardWelcome p twoPowers knowledge reception joy
  exact ⟨both,fun growth => Nat.lt_irrefl _ (fixed ▸ growth)⟩

/-- I-II.33.1 arg. 1, s.c., ad 1. Two applications of a metaphor
do not establish an exclusive predicate. A person can reach out to
another in love and welcome a good within herself by delight. -/
theorem pauls_outward_care_and_isaiahs_inward_welcome_can_both_be_called_breadth
    {P : Type} (p q : P) (cares : P → P → Prop) (receives broad : P → Prop)
    (care : cares p q) (welcomes : receives p)
    (charity : ∀ x y, cares x y → broad x) (joy : ∀ x, receives x → broad x) :
    ((cares p q → broad p) ∧ (receives p → broad p)) ∧ (broad p ∧ cares p q ∧ receives p) ∧ ¬ (∀ x y, cares x y → ¬ receives x) :=
  ⟨⟨charity p q,joy p⟩,⟨joy p welcomes,care,welcomes⟩,fun exclusive => exclusive p q care welcomes⟩

/-- I-II.33.1 s.c. A use of the metaphor to express Zion's joy
provides a scriptural instance. It does not make joy the only
possible sense of breadth in the psalm or in Paul's letter. -/
theorem an_instance_in_isaiah_witnesses_the_image_without_making_its_every_use_univocal
    {U : Type} (isaiah psalm : U) (broad signifiesJoy signifiesLove : U → Prop)
    (prophet : broad isaiah ∧ signifiesJoy isaiah)
    (command : broad psalm ∧ signifiesLove psalm) (distinct : ¬ signifiesJoy psalm) :
    (∃ u, broad u ∧ signifiesJoy u) ∧ (∃ u, broad u ∧ signifiesLove u) ∧
      ¬ (∀ u, broad u → signifiesJoy u) :=
  ⟨⟨isaiah,prophet⟩,⟨psalm,command⟩,fun unique => distinct (unique psalm command.1)⟩

/-- I-II.33.1 arg. 2, ad 2. Some openness to an imagined good and
greater openness to the same good when present are compatible. -/
theorem affective_openness_can_begin_in_desire_and_increase_at_possession :
    ∃ (has : Bool → Prop) (capacity : Bool → Nat),
      (¬ has false ∧ 0 < capacity false) ∧ (has true ∧ capacity false < capacity true) ∧
      ¬ (∀ t, 0 < capacity t → ¬ has t) := by
  refine ⟨fun t => t = true,fun t => if t then 2 else 1,⟨by decide,by decide⟩,⟨rfl,by decide⟩,?_⟩
  exact fun law => law true (by decide) rfl

/-- I-II.33.1 arg. 3, ad 3. Clasping the good and making room
within oneself concern different subjects of predication. -/
theorem holding_the_good_fast_can_coexist_with_openness_in_the_one_who_holds_it
    {P G : Type} (p : P) (g : G) (enjoys retains : P → G → Prop) (openHeart : P → Prop)
    (joy : enjoys p g) (adhesion : ∀ x y, enjoys x y → retains x y)
    (fruition : ∀ x y, enjoys x y → openHeart x) :
    (retains p g ∧ openHeart p) ∧ ¬ (∀ x y, retains x y → ¬ openHeart x) := by
  have hold := adhesion p g joy
  have room := fruition p g joy
  exact ⟨⟨hold,room⟩,fun law => law p g hold room⟩

/-- I-II.33.2 arg. 1-2, co., ad 1-2. Attained and missing can
apply at the same time to different parts of one verse. -/
theorem pleasure_in_a_verse_can_occasion_a_desire_for_what_is_still_unheard
    {P G : Type} (p : P) (first rest : G) (enjoys has wants : P → G → Prop)
    (completes : G → G → Prop) (joy : enjoys p first) (heard : has p first)
    (sequence : completes rest first) (unheard : ¬ has p rest)
    (anticipation : ∀ x g h, enjoys x g → completes h g → ¬ has x h → wants x h) :
    first ≠ rest ∧ enjoys p first ∧ wants p rest := by
  have both := MoralDelightEffects.pleasure_in_a_part_can_prompt_desire_for_the_rest
    enjoys has wants completes p first rest joy sequence unheard anticipation
  exact ⟨fun equal => unheard (equal ▸ heard),both⟩

/-- I-II.33.2 co. Present enjoyment of God can prompt a desire for
fuller knowledge when the limitation lies in the receiver. Lombard
I.1.3 supplies the distinction between present and complete fruition. -/
theorem present_enjoyment_of_a_perfect_good_can_awaken_desire_for_a_fullness_the_pilgrim_lacks
    {P : Type} (p : P) (adheres enjoys sees fullyEnjoys longs : P → Prop)
    (love : adheres p) (noVision : ¬ sees p) (present : ∀ x, adheres x → enjoys x)
    (full : ∀ x, fullyEnjoys x → sees x) (draw : ∀ x, enjoys x → ¬ fullyEnjoys x → longs x)
    (objectPerfect : Prop) (perfection : objectPerfect) :
    objectPerfect ∧ enjoys p ∧ ¬ fullyEnjoys p ∧ longs p := by
  have now := Lombard.pilgrim_enjoyment_without_the_fullness_of_vision
    p adheres enjoys sees fullyEnjoys love noVision present full
  exact ⟨perfection,now.1,now.2,draw p now.1 now.2⟩

/-- I-II.33.2 co. The alternate manuscript reading 'imperfectam'
can describe incomplete possession, but does not itself assert that
the object, considered in itself, is perfect. -/
theorem an_imperfect_object_does_not_supply_the_printed_premise_about_perfection_in_itself :
    ∃ (objectPerfect whollyReceived partiallyReceived : Bool → Prop),
      (objectPerfect true ∧ partiallyReceived true ∧ ¬ whollyReceived true) ∧
      (¬ objectPerfect false ∧ partiallyReceived false ∧ ¬ whollyReceived false) ∧
      ¬ (∀ g, partiallyReceived g → ¬ whollyReceived g → objectPerfect g) := by
  refine ⟨fun g => g = true,fun _ => False,fun _ => True,⟨rfl,trivial,id⟩,⟨by decide,trivial,id⟩,?_⟩
  exact fun law => (by decide : false ≠ true) (law false trivial id)

/-- I-II.33.2 s.c. John 4 speaks of one who drinks well water.
Augustine provides the further signification of worldly pleasure.
A renewed thirst after drinking supplies a witness and leaves other
kinds of pleasure open. -/
theorem augustines_reading_of_the_well_supplies_a_bodily_witness_to_renewed_thirst
    {P : Type} (p : P) (drinks renews bodily : P → Prop) (drinker : drinks p)
    (water : ∀ x, drinks x → renews x) (reading : ∀ x, drinks x → bodily x) :
    (∃ x, bodily x ∧ renews x) ∧ ∃ (enjoys thirsts : Bool → Prop),
      (enjoys true ∧ thirsts true) ∧ (enjoys false ∧ ¬ thirsts false) := by
  exact ⟨⟨p,reading p drinker,water p drinker⟩,fun _ => True,fun x => x = true,
    ⟨trivial,rfl⟩,⟨trivial,by decide⟩⟩

/-- I-II.33.2 co., ad 1. Sirach's appetite for wisdom can concern
a missing good or steadfast delight. An angel already in possession
illustrates the latter sense of thirst. -/
theorem unfailing_relish_in_what_an_angel_possesses_can_survive_the_cessation_of_desire_from_lack
    {P : Type} (p : P) (possesses lacks thirstFromLack wearies : P → Prop)
    (full : possesses p) (possession : ∀ x, possesses x → ¬ lacks x)
    (strict : ∀ x, thirstFromLack x → lacks x) (constancy : ¬ wearies p) :
    (possesses p ∧ ¬ wearies p ∧ ¬ thirstFromLack p) ∧
      ¬ (∀ x, ¬ wearies x → thirstFromLack x) := by
  have done := fun thirst => possession p full (strict p thirst)
  exact ⟨⟨full,constancy,done⟩,fun same => done (same p constancy)⟩

/-- I-II.33.2 arg. 3, co., ad 3. Recollection of a meal can elicit
fresh appetite or aversion, according to the present condition. -/
theorem remembering_the_same_pleasant_food_can_whet_appetite_or_excite_aversion :
    ∃ (remembers hungry desires averse : Bool → Prop),
      (remembers true ∧ hungry true ∧ desires true ∧ ¬ averse true) ∧
      (remembers false ∧ ¬ hungry false ∧ ¬ desires false ∧ averse false) ∧
      ¬ (∀ p, remembers p → desires p) := by
  refine ⟨fun _ => True,fun x => x = true,fun x => x = true,fun x => x = false,
    ⟨trivial,rfl,rfl,by decide⟩,⟨trivial,by decide,by decide,rfl⟩,?_⟩
  exact fun all => (by decide : false ≠ true) (all false trivial)

/-- I-II.33.2 co., ad 3. Fatigue in the bodily operation supporting
contemplation remains compatible with undiminished delight in its object. -/
theorem fatigue_of_a_supporting_power_can_halt_contemplation_without_satiety_with_its_object
    {P : Type} (p : P) (tired continues relishes : P → Prop) (strain : tired p)
    (impediment : ∀ x, tired x → ¬ continues x) (relish : relishes p) :
    ¬ continues p ∧ relishes p ∧ ¬ (∀ x, ¬ continues x → ¬ relishes x) := by
  have halt := impediment p strain
  exact ⟨halt,relish,fun law => law p halt relish⟩


/-- I-II.33.2 co. The Latin personal pronoun and the Greek plural in
1 Peter 1:12 are distinct textual premises. Looking into announced things
can be affirmed while a personal object requires a further interpretation. -/
theorem a_longing_to_look_into_the_proclaimed_things_alone_does_not_identify_its_object_as_a_person :
    ∃ (reports : Bool → Prop) (gazes : Bool → Bool → Prop) (angel things person : Bool),
      things ≠ person ∧ reports things ∧ gazes angel things ∧ ¬ gazes angel person ∧
      ¬ (∀ x, reports x → gazes angel x → gazes angel person) := by
  refine ⟨fun x => x = false,fun _ x => x = false,true,false,true,by decide,rfl,rfl,by decide,?_⟩
  exact fun all => (by decide : true ≠ false) (all false rfl rfl)
end Aquinas.TheBreadthOfTheHeartAndTheThirstOfWisdom
