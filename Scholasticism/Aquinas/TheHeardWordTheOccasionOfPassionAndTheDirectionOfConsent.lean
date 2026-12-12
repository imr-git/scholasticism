import Scholasticism.Aquinas.TheGiftOfFaithAndThePresentationOfWhatIsToBeBelieved

namespace Aquinas.Prima

/-- ST I. 111.2, arg. 1 The ministers called fire in Hebrews. -/
theorem the_preachers_burning_of_a_vice_can_refer_to_a_change_produced_through_a_word_heard_by_a_willing_listener
    (Agent : Type)
    (preacher hearer : Agent)
    (preaches hears chooses : Agent → Prop)
    (kindles : Agent → Agent → Prop)
    (words : preaches preacher ∧ hears hearer)
    (free : chooses hearer)
    (efficacy : ∀ a b, preaches a → hears b → chooses b → kindles a b)
    (other : preacher ≠ hearer)
    : (kindles preacher hearer ∧ chooses hearer) ∧ (∃ a b, a ≠ b ∧ kindles a b ∧ chooses b) := by
  have h := efficacy _ _ words.1 words.2 free
  exact ⟨⟨h,free⟩,⟨preacher,hearer,other,h,free⟩⟩

/-- ST I. 111.2, arg. 2 The reading that adds only. -/
theorem denying_the_introduction_of_a_thought_and_affirming_both_introduction_and_incitement_diverge_on_the_same_agent
    (Agent : Type)
    (devil : Agent)
    (introduces incites : Agent → Prop)
    (excites : incites devil)
    : ((¬ introduces devil ∧ incites devil) → ¬ (introduces devil ∧ incites devil)) ∧ ((introduces devil ∧ incites devil) → ¬ (¬ introduces devil ∧ incites devil)) ∧ incites devil := by
  exact ⟨fun short long => short.1 long.1,fun long short => short.1 long.1,excites⟩

/-- ST I. 111.2, arg. 2 The bodily sign in Bede and Jerome. -/
theorem inferring_a_disposition_from_repeated_looks_can_supply_an_occasion_for_temptation_without_authorship_of_the_thought
    (Agent Object : Type)
    (tempter person : Agent)
    (object : Object)
    (looks inclined : Agent → Object → Prop)
    (estimates prompts : Agent → Agent → Prop)
    (accepts : Agent → Prop)
    (seen : looks person object)
    (infer : ∀ a target, looks a target → estimates tempter a)
    (opportunity : ∀ a target, estimates tempter a → inclined a target → prompts tempter a)
    (inclination : inclined person object)
    (refusal : ¬ accepts person)
    : (estimates tempter person ∧ prompts tempter person ∧ ¬ accepts person) ∧ ¬ (∀ a, prompts tempter a → accepts a) := by
  have h := infer _ _ seen
  have p := opportunity _ _ h inclination
  exact ⟨⟨h,p,refusal⟩,fun f => refusal (f _ p)⟩

/-- ST I. 111.2, arg. 3 Two different relations to an organ. -/
theorem the_dependence_of_present_understanding_on_an_image_does_not_make_every_deliberate_choice_depend_on_the_present_passion
    (Act : Type)
    (refusal : Act)
    (understands usesImage chooses follows : Act → Prop)
    (images : ∀ x, understands x → usesImage x)
    (resistance : chooses refusal ∧ ¬ follows refusal)
    : (∀ x, understands x → usesImage x) ∧ ¬ (∀ x, chooses x → follows x) := by
  exact ⟨images,fun f => resistance.2 (f _ resistance.1)⟩

/-- ST I. 111.2, s. c. The direction of the king’s heart. -/
theorem the_turning_of_a_kings_heart_is_assigned_to_god_while_a_counsellor_can_present_the_king_with_an_object_of_choice
    (Agent : Type)
    (god counsellor king : Agent)
    (directs advises : Agent → Agent → Prop)
    (verse : directs god king)
    (reserve : ∀ a k, directs a k → a = god)
    (counsel : advises counsellor king)
    (apart : counsellor ≠ god)
    : (directs god king ∧ advises counsellor king ∧ ¬ directs counsellor king) ∧ ¬ (∀ a k, advises a k → directs a k) := by
  have n := fun h => apart (reserve _ king h)
  exact ⟨⟨verse,counsel,n⟩,fun f => n (f _ _ counsel)⟩

/-- ST I. 111.2, co. Moving the faculty and presenting its object. -/
theorem giving_the_power_of_rational_appetite_and_presenting_a_good_to_it_are_distinct_grounds_for_attributing_a_movement_of_will
    (Being : Type)
    (god angel : Being)
    (offers inward givesWill effective : Being → Prop)
    (proposal : offers angel)
    (prerequisite : ∀ a, inward a → givesWill a)
    (source : ∀ a, givesWill a → a = god)
    (creature : angel ≠ god)
    (divine : effective god ∧ givesWill god)
    : (offers angel ∧ ¬ inward angel) ∧ (effective god ∧ givesWill god) ∧ ¬ (∀ a, offers a → inward a) := by
  have h := the_angel_who_proposes_a_created_good_does_not_thereby_confer_the_rational_appetite_or_change_its_intrinsic_inclination Being angel god offers inward givesWill proposal prerequisite source creature
  exact ⟨h.1,divine,h.2⟩

/-- ST I. 111.2, co. The second way of moving from outside. -/
theorem the_same_excitation_of_anger_can_precede_consent_in_one_course_and_resistance_in_another
    (Course : Type)
    (yields withstands : Course)
    (anger resists follows : Course → Prop)
    (common : anger yields ∧ anger withstands)
    (yes : follows yields)
    (no : resists withstands)
    (voluntary : ∀ c, resists c → ¬ follows c)
    : (anger withstands ∧ ¬ follows withstands) ∧ yields ≠ withstands ∧ (¬ (∀ c, anger c → follows c)) ∧ ¬ (∀ c, anger c → ¬ follows c) := by
  have h := a_stirred_passion_can_be_resisted_by_the_human_will Course withstands anger resists follows common.2 no voluntary
  exact ⟨h,fun e => h.2 (e ▸ yes),fun f => h.2 (f _ common.2),fun f => f _ common.1 yes⟩

/-- ST I. 111.2, ad 1 The common persuasive office. -/
theorem different_ministers_can_both_be_said_to_inflame_by_persuasion_without_either_determining_the_listeners_consent
    (Agent : Type)
    (preacher angel : Agent)
    (persuades kindles determines : Agent → Prop)
    (acts : persuades preacher ∧ persuades angel)
    (figure : ∀ a, persuades a → kindles a)
    (freedom : ¬ determines preacher ∧ ¬ determines angel)
    : (kindles preacher ∧ ¬ determines preacher) ∧ (kindles angel ∧ ¬ determines angel) ∧ ¬ (∀ a, kindles a → determines a) := by
  have p := figure _ acts.1
  exact ⟨⟨p,freedom.1⟩,⟨figure _ acts.2,freedom.2⟩,fun f => freedom.1 (f _ p)⟩

/-- ST I. 111.2, ad 2 Where the prompting is felt. -/
theorem an_inner_experience_of_prompting_does_not_establish_that_the_prompter_determines_the_use_of_the_cogitative_power
    (Occasion : Type)
    (temptation counsel : Occasion)
    (prompted experienced pursues good mediated divineSource : Occasion → Prop)
    (adverse : prompted temptation ∧ ¬ pursues temptation)
    (experience : ∀ x, prompted x → experienced x)
    (helpful : good counsel ∧ mediated counsel)
    (gift : ∀ x, good x → divineSource x)
    : (experienced temptation ∧ ¬ pursues temptation) ∧ (mediated counsel ∧ divineSource counsel) ∧ ¬ (∀ x, experienced x → pursues x) := by
  have e := experience _ adverse.1
  exact ⟨⟨e,adverse.2⟩,⟨helpful.2,gift _ helpful.1⟩,fun f => adverse.2 (f _ e)⟩

/-- ST I. 111.2, ad 3 What the disanalogy permits together. -/
theorem a_judgment_using_a_phantasm_can_issue_in_the_choice_to_resist_the_passion_present_on_that_occasion
    (Act : Type)
    (restraint : Act)
    (deliberates image feels resists follows : Act → Prop)
    (judgment : deliberates restraint)
    (embodied : ∀ x, deliberates x → image x)
    (conflict : feels restraint ∧ resists restraint)
    (choice : ∀ x, resists x → ¬ follows x)
    : (image restraint ∧ feels restraint ∧ ¬ follows restraint) ∧ ¬ (∀ x, deliberates x → feels x → follows x) := by
  have no := choice _ conflict.2
  exact ⟨⟨embodied _ judgment,conflict.1,no⟩,fun f => no (f _ judgment conflict.1)⟩

end Aquinas.Prima
