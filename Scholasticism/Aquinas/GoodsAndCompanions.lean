import Scholasticism.Aquinas.EmbodimentAndHappiness
import Scholasticism.Aquinas.ScripturalSenses

namespace Aquinas.GoodsAndCompanions

/-- I-II.4.7 arg. 1 and ad 1. The interpretation is supplied separately
    for table, treasure and kingdom. Its consequence is about the goods
    signified, which are what the promises affirm on this reading. -/
theorem the_table_treasure_and_kingdom_can_promise_three_spiritual_goods {W G : Type}
    (table treasure kingdom : W) (joy sufficiency union : G)
    (promised : W → Prop) (signifies : W → G → Prop) (given : G → Prop)
    (texts : promised table ∧ promised treasure ∧ promised kingdom)
    (reading : signifies table joy ∧ signifies treasure sufficiency ∧ signifies kingdom union)
    (meaning : ∀ w g, promised w → signifies w g → given g) :
    given joy ∧ given sufficiency ∧ given union :=
  ⟨meaning _ _ texts.1 reading.1, meaning _ _ texts.2.1 reading.2.1, meaning _ _ texts.2.2 reading.2.2⟩

/-- I-II.4.7 ad 1. Gregory's pedagogical premise concerns moving
    desire from familiar bodily images to an unfamiliar spiritual good. -/
theorem the_instruction_of_desire_can_proceed_through_a_familiar_sensible_likeness {T I : Type}
    (g : T) (spiritual : T → Prop) (sensible : I → Prop)
    (represents apt teaches directsDesire : I → T → Prop)
    (images : ∀ t, spiritual t → ∃ i, sensible i ∧ represents i t)
    (learning : ∀ i t, sensible i → represents i t → apt i t)
    (accessible : ∀ i t, apt i t → teaches i t)
    (gregory : ∀ i t, teaches i t → directsDesire i t) (endGood : spiritual g) :
    ∃ i, represents i g ∧ directsDesire i g := by
  obtain ⟨i, image, taught⟩ := Aquinas.ScripturalSenses.a_beginner_can_be_taught_through_an_apt_image
    spiritual sensible represents apt teaches images learning accessible g endGood
  exact ⟨i, image, gregory _ _ taught⟩

/-- I-II.4.7 arg. 2 and ad 2. The aggregation of perfections in
    the source leaves open separate ownership of their finite bearers. -/
theorem a_perfection_possessed_in_its_source_need_not_be_possessed_in_every_created_bearer {G : Type}
    (g : G) (particular inSource separately needed : G → Prop)
    (gathered : ∀ a, particular a → inSource a) (finite : particular g) (absent : ¬ separately g)
    (necessity : ∀ a, needed a → separately a) :
    inSource g ∧ ¬ needed g ∧ ¬ (∀ a, particular a → separately a) := by
  obtain ⟨all, counter, unneeded⟩ := Aquinas.SenseAndBeatitude.sufficiency_through_a_common_source_does_not_require_possessing_each_good
    particular inSource separately needed g gathered finite absent necessity
  exact ⟨all g finite, unneeded, counter⟩

/-- I-II.4.7 arg. 3 and ad 3. An actual and fitting place does not
    by that fact supply an intrinsic requirement of each possible case. -/
theorem fitting_presence_in_a_place_does_not_by_itself_establish_necessity :
    ∃ (happy inPlace fitting : Bool → Prop),
      happy true ∧ inPlace true ∧ fitting true ∧ ¬ (∀ s, happy s → inPlace s) := by
  exact ⟨fun _ => True, fun s => s = true, fun s => s = true, True.intro, rfl, rfl,
    fun all => (by decide : false ≠ true) (all false True.intro)⟩

/-- I-II.4.7 s.c. In the psalmist's reading adherence to God gives
    the one ultimate object, excluding a further exterior last good. -/
theorem the_psalmists_unique_ultimate_good_excludes_an_additional_exterior_last_object {G : Type}
    (god : G) (desiredAsLast external : G → Prop) (cleaves : desiredAsLast god)
    (alone : ∀ g, desiredAsLast g → g = god) (other : ∀ g, external g → g ≠ god) :
    desiredAsLast god ∧ ¬ ∃ g, external g ∧ desiredAsLast g :=
  ⟨cleaves, fun ⟨g, ext, ultimate⟩ => other g ext (alone g ultimate)⟩

/-- I-II.4.7 co. The same good can be an instrument of present virtue
    and unnecessary to the blessed in both possible bodily states. -/
theorem an_instrument_for_present_virtue_can_be_unneeded_in_final_vision {P G : Type}
    (wayfarer saint : P) (g : G) (blessed separated spiritual animalLife : P → Prop)
    (needs : P → G → Prop) (external : G → Prop) (now : needs wayfarer g)
    (states : ∀ x, blessed x → separated x ∨ spiritual x)
    (apart : ∀ x, separated x → ¬ animalLife x) (raised : ∀ x, spiritual x → ¬ animalLife x)
    (instrument : ∀ x y, external y → needs x y → animalLife x) (h : blessed saint) (ext : external g) :
    needs wayfarer g ∧ ¬ needs saint g ∧ wayfarer ≠ saint := by
  have thenAbsent := Aquinas.MoralConditions.animal_instruments_and_final_vision
    blessed separated spiritual animalLife needs external saint g states apart raised instrument h ext
  exact ⟨now, thenAbsent, fun e => thenAbsent (e ▸ now)⟩

/-- I-II.4.7 co. The practical exercise has additional instruments.
    Inclusion plus one further witness proves a strict comparison. -/
theorem active_virtue_can_require_more_external_instruments_than_contemplation {G : Type}
    (both additional : G) (contemplative active : G → Prop) (necessary : contemplative both)
    (common : ∀ g, contemplative g → active g) (exercise : active additional) (extra : ¬ contemplative additional) :
    active both ∧ (∃ g, active g ∧ ¬ contemplative g) ∧ ¬ (∀ g, active g → contemplative g) :=
  ⟨common _ necessary, ⟨additional, exercise, extra⟩, fun all => extra (all _ exercise)⟩

/-- I-II.4.8 arg. 1 and ad 1. Divine recognition suffices for the
    glory in question under the stated reading, even without human publicity. -/
theorem glory_before_god_can_be_present_without_fame_among_many_people {P : Type}
    (p : P) (knownToGod widelyKnown glory : P → Prop) (divine : knownToGod p)
    (hidden : ¬ widelyKnown p) (reading : ∀ x, knownToGod x → glory x) :
    glory p ∧ ¬ (∀ x, glory x → widelyKnown x) :=
  ⟨reading _ divine, fun all => hidden (all _ (reading _ divine))⟩

/-- I-II.4.8 arg. 2 and ad 2. Boethius's maxim in the restricted
    domain leaves a sufficient good outside that domain. -/
theorem the_maxim_about_unshared_goods_needs_its_restriction_to_insufficiency {G : Type}
    (god : G) (full shared enjoyed : G → Prop) (sufficient : full god) (alone : ¬ shared god)
    (joy : enjoyed god) (maxim : ∀ g, ¬ full g → ¬ shared g → ¬ enjoyed g) :
    (∀ g, ¬ full g → enjoyed g → ¬ ¬ shared g) ∧ ¬ (∀ g, ¬ shared g → ¬ enjoyed g) ∧ full god :=
  ⟨fun g lacks glad solitary => maxim g lacks solitary glad, fun all => all _ alone joy, sufficient⟩

/-- I-II.4.8 arg. 3 and ad 3. The solitary-soul supposition tests
    whether conditional love of every neighbor implies that one exists. -/
theorem one_blessed_soul_can_love_god_and_satisfy_the_condition_to_love_every_neighbor :
    ∃ (blessed lovesGod : Unit → Prop) (neighbor loves : Unit → Unit → Prop),
      blessed () ∧ lovesGod () ∧ (∀ x y, lovesGod x → neighbor x y → loves x y) ∧
      ¬ (∃ x, neighbor () x) := by
  exact ⟨fun _ => True, fun _ => True, fun x y => x ≠ y, fun _ _ => True,
    True.intro, True.intro, fun _ _ _ _ => True.intro, fun ⟨x, h⟩ => by cases x; exact h rfl⟩

/-- I-II.4.8 s.c. The identification of the wisdom of Wisdom 7 with
    contemplation and the completeness claim are distinct premises. -/
theorem wisdoms_communicating_every_needed_good_rules_out_a_remaining_deficiency {P G : Type}
    (p : P) (contemplates wisdom : P → Prop) (needed possesses : P → G → Prop) (vision : contemplates p)
    (identification : ∀ x, contemplates x → wisdom x) (promise : ∀ x g, wisdom x → needed x g → possesses x g) :
    ¬ ∃ g, needed p g ∧ ¬ possesses p g :=
  fun ⟨g, requiresGood, absent⟩ => absent (promise _ g (identification _ vision) requiresGood)

/-- I-II.4.8 co. The friend is beneficiary, example, and helper in
    good action. The same person's sufficiency in other respects
    does not remove these relations to another person. -/
theorem friends_can_be_the_beneficiaries_examples_and_helpers_of_good_action {P : Type}
    (p f : P) (friend benefits observes helpedBy : P → P → Prop) (goodWorker rejoices : P → Prop)
    (company : friend p f) (worthy : goodWorker f) (beneficence : ∀ x y, friend x y → benefits x y)
    (observing : ∀ x y, friend x y → goodWorker y → observes x y)
    (delight : ∀ x y, observes x y → goodWorker y → rejoices x) (aid : ∀ x y, friend x y → helpedBy x y) :
    benefits p f ∧ rejoices p ∧ helpedBy p f :=
  ⟨beneficence _ _ company, delight _ _ (observing _ _ company worthy) worthy, aid _ _ company⟩

/-- I-II.4.8 co. Other blessed persons can add joy in a shared good
    even when none supplies a missing constituent of happiness. -/
theorem the_company_of_a_friend_can_add_joy_without_supplying_a_missing_good {P : Type}
    (p f : P) (happy full lacks needsFriends : P → Prop) (friend jointJoy : P → P → Prop)
    (divine : ∀ x, happy x → full x) (perfection : ∀ x, full x → ¬ lacks x)
    (need : ∀ x, needsFriends x → lacks x) (blessed : happy p) (company : friend p f)
    (sharing : ∀ x y, happy x → friend x y → jointJoy x y) :
    jointJoy p f ∧ ¬ needsFriends p :=
  ⟨sharing _ _ blessed company,
    Aquinas.MoralConditions.fullness_suffices_without_companions happy full lacks needsFriends p divine perfection need blessed⟩

end Aquinas.GoodsAndCompanions
