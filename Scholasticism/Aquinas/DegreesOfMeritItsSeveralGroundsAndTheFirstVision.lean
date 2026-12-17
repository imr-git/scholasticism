import Scholasticism.Lombard.TwoWillsAndMeritArguments
import Scholasticism.Aquinas.FirstSanctificationAndTheExerciseOfChoice

namespace Aquinas.DegreesOfMeritItsSeveralGroundsAndTheFirstVision

/-- III.34.3, arg. 1. The objection compares the first created instant of the angel and of Christ’s soul. The angelic impossibility of initial sin transfers to merit in Christ only through a symmetry between choosing good and choosing evil. -/
theorem a_symmetry_between_the_first_use_of_freedom_for_good_and_for_evil_would_transfer_the_angelic_impossibility
    {S : Type}
    (angel christ : S)
    (firstSin firstMerit : S → Prop)
    (angelic : ¬ firstSin angel)
    (symmetry : firstMerit christ → firstSin angel) :
    ¬ firstMerit christ := fun reward => angelic (symmetry reward)

/-- III.34.3, ad 1. The reply treats evil as a departure from the natural orientation of freedom. Given an intact initial will and an act proceeding toward good under grace, the conditions for merit may obtain while the prior deviation required for sin is absent. -/
theorem an_intact_will_can_turn_to_good_at_its_beginning_though_a_defect_presupposes_the_good_from_which_it_departs
    {T : Type}
    (first : T)
    (gracedTurn merits deviation sins : T → Prop)
    (good : gracedTurn first)
    (reward : ∀ t, gracedTurn t → merits t)
    (sound : ¬ deviation first)
    (defect : ∀ t, sins t → deviation t) :
    (merits first ∧ ¬ sins first) ∧ ¬ (∀ t, merits t → sins t) := ⟨⟨reward _ good,fun sin => sound (defect _ sin)⟩,fun all => sound (defect _ (all _ (reward _ good)))⟩

/-- III.34.3, arg. 2. The objector takes every feature present at natural generation to arise from common nature and treats the merely natural as insufficient for merit. Applying both premises excludes the initial act’s meritorious character. -/
theorem the_universal_identification_of_initial_gifts_with_natural_endowments_would_exclude_merit_by_them
    {A : Type}
    (act : A)
    (initiallyPresent merelyNatural meritorious : A → Prop)
    (first : initiallyPresent act)
    (ordinary : ∀ x, initiallyPresent x → merelyNatural x)
    (insufficiency : ∀ x, merelyNatural x → ¬ meritorious x) :
    ¬ meritorious act := insufficiency _ (ordinary _ first)

/-- III.34.3, ad 2. Aquinas distinguishes what the common course of nature supplies from grace freely given at the beginning. Being natural by likeness through its presence from the origin does not classify the gift as supplied by common nature. -/
theorem a_graced_gift_present_at_the_origin_excludes_the_rule_that_every_initial_endowment_arises_from_common_nature
    {G : Type}
    (christicGift : G)
    (initial givenByGrace fromCommonNature enablesMerit : G → Prop)
    (given : initial christicGift ∧ givenByGrace christicGift)
    (gift : ∀ x, givenByGrace x → ¬ fromCommonNature x ∧ enablesMerit x) :
    enablesMerit christicGift ∧ ¬ (∀ x, initial x → fromCommonNature x) := ⟨(gift _ given.2).2,fun all => (gift _ given.2).1 (all _ given.1)⟩

/-- III.34.3, arg. 3. The objection says an initial meritorious title makes the good one’s own. It opposes an initial merit for that good to a subsequent merit, presupposing that an existing title excludes a further ground. -/
theorem if_already_having_a_title_precludes_meriting_again_any_later_merit_for_the_same_good_rules_out_the_first_title
    {G : Type}
    (glory : G)
    (firstMerit alreadyTitled laterMerit : G → Prop)
    (initialTitle : ∀ g, firstMerit g → alreadyTitled g)
    (exclusion : ∀ g, alreadyTitled g → ¬ laterMerit g)
    (passion : laterMerit glory) :
    ¬ firstMerit glory := fun first => exclusion _ (initialTitle _ first) passion

/-- III.34.3, ad 3. Aquinas differentiates a further cause for the same bodily immortality from making the reward more due. Lombard III.18 c.2 differentiates many acts from a higher degree of charity. The shared comparison and the particular grounds are proved separately. -/
theorem one_reward_can_have_distinct_meritorious_grounds_without_an_increase_in_the_charity_of_the_agent
    {T G : Type}
    (first passion : T)
    (immortality : G)
    (acts charity : T → Nat)
    (grounds : T → G → Prop)
    (more : acts first < acts passion)
    (fullness : charity first = charity passion)
    (beginning : grounds first immortality)
    (later : grounds passion immortality) :
    (∃ a b, a ≠ b ∧ grounds a immortality ∧ grounds b immortality) ∧ ¬ (∀ a b, acts a < acts b → charity a < charity b) := by
  have degrees := Lombard.a_greater_number_of_meritorious_acts_does_not_require_a_greater_degree_of_charity first passion acts charity more fullness
  have diff : first ≠ passion := by
    intro same
    subst passion
    exact (Nat.lt_irrefl _) more
  exact ⟨⟨first,passion,diff,beginning,later⟩,degrees.2⟩

/-- III.34.3, s. c.. The counterauthority assumes no possible advance in Christ’s own soul with respect to merit. The objection would leave just such an advance if the first act lacked merit. The same maxim occurs in Lombard III.18 and the gloss on the lampstand in Exodus 25:31. -/
theorem the_claim_that_christs_soul_has_no_room_for_progress_excludes_a_gap_before_its_first_merit_under_the_posited_test
    {T : Type}
    (first : T)
    (merits : T → Prop)
    (couldAdvance : Prop)
    (fullness : ¬ couldAdvance)
    (gap : ¬ merits first → couldAdvance) :
    merits first := by
  exact Classical.byContradiction (fun absent => fullness (gap absent))

/-- III.34.3, co.. Aquinas distinguishes sanctification that involves the recipient’s own act from infant sanctification through another’s faith. His stated ordering excludes the latter as an exhaustive description of the one who sanctifies others. A graced personal turning toward God then meets the criterion of merit. -/
theorem the_perfection_of_the_sanctified_agent_supplies_a_personal_act_as_the_ground_of_initial_merit
    {T : Type}
    (first : T)
    (perfect dependentOnly graced turns merits : T → Prop)
    (full : perfect first)
    (perfection : ∀ t, perfect t → ¬ dependentOnly t)
    (modes : ∀ t, perfect t → dependentOnly t ∨ turns t)
    (source : graced first)
    (criterion : ∀ t, graced t → turns t → merits t) :
    turns first ∧ merits first := by
  have turn : turns first := (modes _ full).resolve_left (perfection _ full)
  exact ⟨turn,Aquinas.Tertia.graced_free_choice_contributes_the_principle_of_merit T first graced turns merits source turn criterion⟩

/-- III.34.4, arg. 1. The objector treats the state of a comprehensor as the principal reward and applies strict precedence of merit to that reward. At a first instant the assumed precedence is impossible. -/
theorem taking_the_first_merit_to_be_the_ground_of_beatific_vision_would_require_an_earlier_instant_if_merit_precedes_reward
    {T : Type}
    (first : T)
    (earlier : T → T → Prop)
    (earnsVision sees : T → Prop)
    (onset : ¬ (∃ t, earlier t first))
    (precedence : ∀ t, sees t → ∃ s, earlier s t ∧ earnsVision s) :
    ¬ sees first := by
  intro vision
  obtain ⟨s,early,_⟩ := precedence _ vision
  exact onset ⟨s,early⟩

/-- III.34.4, ad 1. Aquinas identifies the merited good here as bodily glory. A person may possess glory of soul before bodily immortality. The witness blocks the objector’s inference that every glory Christ possesses is acquired at that later moment. -/
theorem the_priority_of_merit_for_bodily_glory_supplies_no_priority_requirement_for_the_already_possessed_vision
    {G : Type}
    (soul body : G)
    (possessedInitially acquiredThroughPassion : G → Prop)
    (vision : possessedInitially soul)
    (free : ¬ acquiredThroughPassion soul)
    (risen : acquiredThroughPassion body) :
    (possessedInitially soul ∧ soul ≠ body) ∧ ¬ (∀ g, possessedInitially g → acquiredThroughPassion g) := by
  have distinct : soul ≠ body := fun eq => free (eq ▸ risen)
  exact ⟨⟨vision,distinct⟩,fun all => free (all _ vision)⟩

/-- III.34.4, arg. 2. The objector reads Luke 24:26 about entering glory after suffering as a prerequisite for every glory. With no Passion at conception, prior beatific vision would then be excluded. -/
theorem applying_lukes_sequence_of_passion_and_glory_to_every_form_of_glory_would_exclude_an_earlier_vision
    {T : Type}
    (first : T)
    (sees glorified hasSuffered : T → Prop)
    (visionIsGlory : ∀ t, sees t → glorified t)
    (order : ∀ t, glorified t → hasSuffered t)
    (onset : ¬ hasSuffered first) :
    ¬ sees first := fun act => onset (order _ (visionIsGlory _ act))

/-- III.34.4, arg. 3. The objection uses the actual fall as evidence that ordinary humans and angels were not all created blessed. Passing from that claim to what Christ can receive as human requires a further uniformity assumption. -/
theorem the_existence_of_a_fallen_creature_rules_out_universal_initial_beatitude_under_the_assumption_of_its_stability
    {P : Type}
    (fallen : P)
    (blessedInitially laterSins : P → Prop)
    (sin : laterSins fallen)
    (stability : ∀ p, blessedInitially p → ¬ laterSins p) :
    ¬ blessedInitially fallen ∧ ¬ (∀ p, blessedInitially p) := ⟨fun b => stability _ b sin,fun all => stability _ (all _) sin⟩

/-- III.34.4, ad 3. The reply appeals to Christ as God and man. Under his unique personal union his humanity can be blessed from the beginning. An ordinary instance lacking that privilege cannot make its absence necessary to being human. -/
theorem a_prerogative_of_the_assumed_humanity_can_distinguish_it_from_other_creatures_without_denial_of_its_humanity
    {P : Type}
    (christ other : P)
    (human united blessedInitially : P → Prop)
    (assumed : human christ ∧ united christ)
    (prerogative : ∀ p, united p → blessedInitially p)
    (ordinary : human other ∧ ¬ blessedInitially other) :
    (human christ ∧ blessedInitially christ) ∧ ¬ (∀ p q, human p → human q → (blessedInitially p ↔ blessedInitially q)) := ⟨⟨assumed.1,prerogative _ assumed.2⟩,fun rule => ordinary.2 ((rule _ _ assumed.1 ordinary.1).mp (prerogative _ assumed.2))⟩

/-- III.34.4, s. c.. Aquinas reads the assumed one of Psalm 64:5 as the humanity united to the Word. Lombard reads the same verse and distinguishes assumption of a nature from assumption of an antecedent human person. Aquinas adds the first-instant inference. -/
theorem the_psalms_blessed_recipient_can_be_the_assumed_humanity_without_positing_an_independently_subsisting_human_person
    {T : Type}
    (first : T)
    (alive united independent antecedent blessed : T → Prop)
    (soul : alive first)
    (assumption : ∀ t, alive t → united t)
    (personal : ∀ t, antecedent t → independent t)
    (unity : ∀ t, united t → ¬ independent t)
    (psalm : ∀ t, united t → blessed t) :
    blessed first ∧ ¬ (∃ t, alive t ∧ antecedent t) := ⟨psalm _ (assumption _ soul),Lombard.a_rational_soul_always_united_to_another_does_not_supply_an_antecedent_human_person alive united independent antecedent assumption personal unity⟩

end Aquinas.DegreesOfMeritItsSeveralGroundsAndTheFirstVision
