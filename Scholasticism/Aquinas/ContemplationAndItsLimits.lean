import Scholasticism.Aquinas.ApprehensionAndFruition
import Scholasticism.Aquinas.AttainmentOfTheEnd

namespace Aquinas.ContemplationAndItsLimits

/-- I-II.3.5 arg. 1 and ad 1. Knowledge as cause of an artifact
    gives a proportional likeness. The divine essence is unproduced,
    so God's principal object also falls outside productive knowing
    considered precisely as productive. -/
theorem productive_likeness_leaves_the_unproduced_principal_object_outside_its_scope {G : Type}
    (god artifact : G) (productive knows made : G → Prop)
    (work : productive artifact) (causality : ∀ x, productive x → made x)
    (selfKnowledge : knows god) (essential : ¬ made god) :
    made artifact ∧ knows god ∧ ¬ productive god ∧ artifact ≠ god := by
  have result := causality _ work
  exact ⟨result, selfKnowledge, fun h => essential (causality _ h), fun e => essential (e ▸ result)⟩

/-- I-II.3.5 arg. 2 and ad 2. Directing someone to a good can
    precede possession. Contemplation's own good is truth possessed
    in the intellect. If the good is perfect it perfects the person. -/
theorem directing_to_a_good_and_possessing_truth_in_act_have_different_conditions {S : Type}
    (counsel vision : S) (directs possesses perfected : S → Prop)
    (order : directs counsel) (absent : ¬ possesses counsel) (truth : possesses vision)
    (whole : ∀ s, possesses s → perfected s) :
    perfected vision ∧ ¬ (∀ s, directs s → possesses s) ∧ vision ≠ counsel :=
  ⟨whole _ truth, fun all => absent (all _ order), fun e => absent (e ▸ truth)⟩

/-- I-II.3.5 arg. 3 and ad 3. The objection about human acts and
    passions depends on taking the regulating subject as its own end. -/
theorem attention_to_ones_own_acts_does_not_identify_the_self_with_the_extrinsic_end {G : Type}
    (self god : G) (regulates contemplates : G → G → Prop) (act vision : G)
    (own : regulates act self) (object : contemplates vision god) (external : god ≠ self) :
    (∃ x, regulates x self) ∧ (∃ x g, contemplates x g ∧ g ≠ self) :=
  ⟨⟨act, own⟩, vision, god, object, external⟩

/-- I-II.3.5 s.c. and co., second argument. Augustine's promised
    end of actions agrees with the exclusion of practical acts that
    have a further end, even if the acts they direct also have ends. -/
theorem the_further_end_of_the_directed_action_excludes_practical_direction_as_final {A : Type}
    (last : A) (practical contemplative : A → Prop) (serves : A → A → Prop)
    (division : practical last ∨ contemplative last)
    (action : ∀ a, practical a → ∃ b c, serves a b ∧ serves b c)
    (complete : Aquinas.MoralCandidates.Final serves last) : contemplative last := by
  apply Aquinas.MoralAttainment.contemplation_and_finality practical contemplative serves last division _ complete
  intro a h
  obtain ⟨b, _, ab, _⟩ := action _ h
  exact ⟨b, ab⟩

/-- I-II.3.5 co., first argument. Both the faculty and the object
    specify the best operation. The divine good is the stated best
    object of intellect and contemplation is its mode of attainment. -/
theorem the_best_operation_of_the_best_faculty_is_specified_by_the_divine_object {A P G : Type}
    (a : A) (intellect : P) (god : G) (faculty : A → P) (object : A → G)
    (best : A → Prop) (contemplates : A → G → Prop) (last : best a)
    (excellence : ∀ x, best x → faculty x = intellect ∧ object x = god)
    (mode : ∀ x, faculty x = intellect → object x = god → contemplates x god) :
    faculty a = intellect ∧ contemplates a god := by
  obtain ⟨capacity, target⟩ := excellence _ last
  exact ⟨capacity, mode _ capacity target⟩

/-- I-II.3.5 co., third argument. The comparison with angels and
    with animals introduces an axiology of likeness. It ranks principal
    and secondary participation without excluding practical activity. -/
theorem a_secondary_practical_share_can_coexist_with_the_primacy_of_contemplation {A : Type}
    (view action : A) (sharedAbove sharedBelow humanShare : A → Prop)
    (higher : A → A → Prop) (angels : sharedAbove view) (animals : sharedBelow action)
    (criterion : ∀ a b, sharedAbove a → sharedBelow b → higher a b)
    (virtue : humanShare action) : higher view action ∧ humanShare action :=
  ⟨criterion _ _ angels animals, virtue⟩

/-- I-II.3.6 arg. 1 and ad 1. Aristotle's three habits can exhaust
    a classification within this-life contemplative excellence without
    classifying every object of perfect happiness. -/
theorem the_three_speculative_habits_can_exhaust_an_order_without_exhausting_perfection {G : Type}
    (science wisdom understanding beyond : G) (present : G → Prop)
    (division : ∀ x, present x → x = science ∨ x = wisdom ∨ x = understanding)
    (other : beyond ≠ science ∧ beyond ≠ wisdom ∧ beyond ≠ understanding) : ¬ present beyond := by
  intro h
  rcases division _ h with a | b | c
  · exact other.1 a
  · exact other.2.1 b
  · exact other.2.2 c

/-- I-II.3.6 arg. 2 and ad 2. I-II.1.6 already distinguishes
    being loved for its own sake from being the exhaustive good. -/
theorem intrinsic_desire_for_science_is_compatible_with_partial_participation {G : Type}
    (science last further : G) (forItself desired : G → Prop) (within : G → G → Prop)
    (intrinsic : forItself science) (part : within science last) (wanted : desired further)
    (all : ∀ x, desired x → within x last) (gap : ¬ within further science) :
    forItself science ∧ within science last ∧ science ≠ last :=
  Aquinas.AttainmentOfTheEnd.a_science_can_be_sought_for_itself_and_belong_to_a_more_complete_good
    science last further forItself desired within intrinsic part wanted all gap

/-- I-II.3.6 arg. 3 and ad 3. Acquired science genuinely actualizes
    the intellect, although one remaining object excludes full actuality. -/
theorem actualization_with_respect_to_one_truth_leaves_open_another_truth {G : Type}
    (learned further : G) (known required : G → Prop)
    (act : known learned) (horizon : required further) (absent : ¬ known further) :
    (∃ g, known g) ∧ ¬ (∀ g, required g → known g) ∧ learned ≠ further :=
  ⟨⟨learned, act⟩, fun all => absent (all _ horizon), fun e => absent (e ▸ act)⟩

/-- I-II.3.6 s.c. The reading of Jeremiah 9 concerns acquired
    wisdom. The normative bridge says one may glory in the ultimate good. -/
theorem jeremiahs_prohibition_excludes_acquired_wisdom_under_the_rule_for_final_glory {G : Type}
    (wisdom : G) (ultimate mayGlory : G → Prop)
    (rule : ∀ x, ultimate x → mayGlory x) (reading : ¬ mayGlory wisdom) : ¬ ultimate wisdom :=
  fun h => reading (rule _ h)

/-- I-II.3.6 co. The reach of a science is bounded by that of its
    principles. A particular sensible form, e.g. a stone's, can have
    intelligibility by participation without revealing a separate essence. -/
theorem a_sensible_form_can_instruct_without_disclosing_a_separate_essence {G : Type}
    (stone separate : G) (byScience throughPrinciples fromSense participates : G → Prop)
    (known : byScience stone) (light : ∀ g, fromSense g → participates g)
    (inference : ∀ g, byScience g → throughPrinciples g) (origin : ∀ g, throughPrinciples g → fromSense g)
    (beyond : ¬ fromSense separate) :
    participates stone ∧ ¬ byScience separate ∧ stone ≠ separate := by
  have limited := Aquinas.MoralAttainment.scope_of_speculative_science byScience throughPrinciples fromSense
    separate inference origin beyond
  exact ⟨light _ (origin _ (inference _ known)), limited, fun e => limited (e ▸ known)⟩

/-- I-II.3.6 co. The animal with a particular prudent-like instinct
    illustrates a resemblance to rational deliberation without identity. -/
theorem a_particular_prudent_like_instinct_does_not_supply_the_rational_account_of_actions {P : Type}
    (animal : P) (instinct reason prudent : P → Prop) (observed : instinct animal)
    (bounded : ¬ reason animal) (full : ∀ x, prudent x → reason x) :
    instinct animal ∧ ¬ prudent animal ∧ ¬ (∀ x, instinct x → prudent x) :=
  ⟨observed, fun h => bounded (full _ h), fun all => bounded (full _ (all _ observed))⟩

/-- I-II.3.5 ad 1. Productive knowledge resembles the divine by
    proportionality; contemplation can be united with the very object.
    Aquinas's preference requires the explicit ordering of those likenesses. -/
theorem likeness_by_union_can_outrank_likeness_by_causal_proportion {A G : Type}
    (production contemplation : A) (divine : G) (proportion : A → Prop)
    (united : A → G → Prop) (closer : A → A → Prop) (analogy : proportion production)
    (participation : united contemplation divine)
    (criterion : ∀ x y, united x divine → proportion y → closer x y)
    (strict : ∀ x, ¬ closer x x) : closer contemplation production ∧ contemplation ≠ production := by
  have precedence := criterion _ _ participation analogy
  exact ⟨precedence, fun e => strict production (e ▸ precedence)⟩

/-- I-II.3.6 co. The lower form perfects intellect through a borrowed
    likeness. Reduction of what is by another to what is by itself is
    an additional metaphysical premise, distinguished from sensory origin. -/
theorem a_borrowed_intelligible_perfection_points_to_a_higher_source {G : Type}
    (stone : G) (lower instructs higher : G → Prop) (participates : G → G → Prop)
    (material : lower stone) (learned : instructs stone)
    (derivation : ∀ x, lower x → instructs x → ∃ y, participates x y ∧ higher y)
    (orders : ∀ x, lower x → ¬ higher x) :
    ∃ source, participates stone source ∧ higher source ∧ stone ≠ source := by
  obtain ⟨y, share, high⟩ := derivation _ material learned
  exact ⟨y, share, high, fun eq => orders _ material (eq ▸ high)⟩

end Aquinas.ContemplationAndItsLimits
