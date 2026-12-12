import Scholasticism.Aquinas.FameAndPower
import Scholasticism.Aquinas.HumanSoul

namespace Aquinas.BodyAndPleasure

/-- I-II.2.5 arg. 1 and ad 1. Sirach compares health to riches.
    Priority over exterior wealth still allows a good superior to health. -/
theorem health_can_outrank_wealth_and_still_have_a_superior_good {G : Type}
    (wealth health wisdom : G) (higher : G → G → Prop)
    (bodily : higher health wealth) (interior : higher wisdom health)
    (trans : ∀ x y z, higher x y → higher y z → higher x z) :
    higher wisdom wealth ∧ ¬ (∀ g, ¬ higher g health) := ⟨trans _ _ _ interior bodily, fun h => h _ interior⟩

/-- I-II.2.5 arg. 2 and ad 2. Being without restriction includes every
    perfection. Bare existence in a particular participates in a smaller
    range than a living being. These are distinct comparisons. -/
theorem being_without_restriction_and_bare_participated_being_have_different_ranges {K : Type}
    (life : K) (full bare living : K → Prop)
    (unrestricted : ∀ k, full k) (retained : ∀ k, bare k → living k)
    (addition : living life) (lack : ¬ bare life) :
    (∀ k, living k → full k) ∧ (∀ k, bare k → living k) ∧ ¬ (∀ k, living k → bare k) :=
  ⟨fun k _ => unrestricted k, retained, fun h => lack (h _ addition)⟩

/-- I-II.2.5 arg. 3 and ad 3. One source of being is also the common
    end. Different degrees of likeness leave room for living and knowing
    subjects to exceed what belongs to bare existence. -/
theorem a_shared_source_of_being_leaves_unequal_modes_of_participation {P G : Type}
    (first : G) (source goal : P → G) (degree : P → Nat) (stone sage : P)
    (origin : ∀ x, source x = first) (correspondence : ∀ x, goal x = source x)
    (different : degree stone < degree sage) :
    goal stone = goal sage ∧ ¬ (∀ x y, degree x = degree y) :=
  ⟨Aquinas.AttainmentOfTheEnd.a_common_first_principle_gives_a_common_end_under_the_correspondence_premise
    source goal first origin correspondence stone sage, fun h => Nat.ne_of_lt different (h _ _)⟩

/-- I-II.2.5 s.c. Individual comparisons of bodily excellences with
    animals refute their being the measure of distinctively human happiness. -/
theorem an_animal_that_surpasses_a_human_on_a_trait_refutes_that_trait_as_measure {P : Type}
    (human animal : P) (rank : P → Nat) (above : P → P → Prop)
    (happiness : above human animal) (bodily : rank human < rank animal) :
    ¬ (∀ x y, above x y → rank y < rank x) :=
  fun measure => Nat.lt_irrefl _ (Nat.lt_trans bodily (measure human animal happiness))

/-- I-II.2.5 co., first argument. Keeping a ship in being makes navigation
    possible. An entrusted being can similarly have a purpose beyond
    bare preservation. The positive ordering is needed in both cases. -/
theorem preserving_an_entrusted_thing_is_intermediate_if_it_serves_a_further_end {G : Type}
    (hull voyage life last : G) (serves : G → G → Prop)
    (seamanship : serves hull voyage) (humanVocation : serves life last) :
    ¬ Aquinas.MoralCandidates.Final serves hull ∧ ¬ Aquinas.MoralCandidates.Final serves life :=
  ⟨fun final => final _ seamanship, fun final => final _ humanVocation⟩

/-- I-II.2.5 co., second argument. Even if preservation is granted as
    an aim, the body is an instrument of the soul's exercise. -/
theorem bodily_preservation_retains_an_instrumental_role_when_human_life_is_preserved {G : Type}
    (body : G) (bodily operation : G → Prop) (serves : G → G → Prop)
    (bodyGood : bodily body) (use : ∀ x, bodily x → ∃ y, operation y ∧ serves x y) :
    (∃ y, operation y ∧ serves body y) ∧ ¬ Aquinas.MoralCandidates.Final serves body :=
  ⟨use _ bodyGood, Aquinas.MoralCandidates.bodily_goods_instrumental serves bodily operation use bodyGood⟩

/-- I-II.2.6 arg. 1 and ad 1. An act of delight may lack a further
    final cause yet have an object from which its motivating character comes. -/
theorem an_intrinsically_wanted_delight_can_receive_its_motive_from_a_good {G : Type}
    (joy good : G) (forEnd motivatedBy : G → G → Prop)
    (forItself : ∀ x, ¬ forEnd joy x) (rest : motivatedBy joy good) :
    Aquinas.MoralCandidates.Final forEnd joy ∧ ¬ (∀ x, ¬ motivatedBy joy x) :=
  ⟨forItself, fun all => all _ rest⟩

/-- I-II.2.6 arg. 2 and ad 2. An especially perceptible experience can
    draw more attention while belonging lower in the ranking of goods. -/
theorem sensible_salience_can_explain_stronger_attraction_to_a_lesser_good :
    ∃ (salience attraction excellence : Bool → Nat),
      (∀ x y, salience x < salience y → attraction x < attraction y) ∧
      attraction false < attraction true ∧ excellence true < excellence false :=
  ⟨fun x => if x then 1 else 0, fun x => if x then 1 else 0,
    fun x => if x then 0 else 1, fun _ _ h => h, by decide, by decide⟩

/-- I-II.2.6 arg. 3 and ad 3. It can be true of everyone that they
    desire a delight through some good. This does not select one common
    delight, or make the delight the cause of the good's desirability. -/
theorem everyone_can_seek_delight_through_a_good_without_seeking_one_identical_delight :
    ∃ (takesPleasure : Bool → Bool → Prop) (forGood : Bool → Bool → Prop),
       (∀ p, ∃ g, takesPleasure p g ∧ forGood p g) ∧ ¬ (∃ g, ∀ p, takesPleasure p g) := by
  refine ⟨fun p g => p = g, fun p g => p = g, fun p => ⟨p, rfl, rfl⟩, ?_⟩
  rintro ⟨g, h⟩
  exact Bool.false_ne_true ((h false).trans (h true).symm)

/-- I-II.2.6 s.c. Boethius supplies two distinct tests: sad aftermath
    and bodily enjoyment in an animal without beatitude. -/
theorem sensitive_delight_can_leave_regret_and_can_belong_to_a_nonrational_subject {P : Type}
    (human beast : P) (pleased regrets rational happy : P → Prop)
    (episode : pleased human ∧ regrets human) (senses : pleased beast) (brute : ¬ rational beast)
    (mode : ∀ p, happy p → rational p) :
    (∃ p, pleased p ∧ regrets p) ∧ ¬ (∀ p, pleased p → happy p) :=
  ⟨⟨human, episode⟩, fun all => brute (mode _ (all _ senses))⟩

/-- I-II.2.6 co. Even the joy consequent on complete attainment is a
    proper accident. What makes this argument turn is the direction of
    dependence, which a coextensive property may still have. -/
theorem joy_at_perfect_possession_can_be_coextensive_without_being_its_essence {P G : Type}
    (joy attainment : G) (has : P → G → Prop) (follows : G → G → Prop)
    (always : ∀ p, has p joy ↔ has p attainment) (consequent : follows joy attainment)
    (asymmetry : ∀ x y, follows x y → ¬ follows y x) :
    (∀ p, has p joy ↔ has p attainment) ∧ joy ≠ attainment :=
  ⟨always, Aquinas.MoralCandidates.delight_follows_possession follows joy attainment consequent asymmetry⟩

/-- I-II.2.6 co. A sensible object limits this delight's range. An
    intelligible good outside that range witnesses the insufficiency
    relative to the whole human subject. -/
theorem an_object_beyond_sense_excludes_the_adequacy_of_bodily_pleasure {G : Type}
    (joy wisdom : G) (sensible sought : G → Prop) (supplies : G → G → Prop)
    (range : ∀ g, supplies joy g → sensible g) (intelligible : ¬ sensible wisdom)
    (desired : sought wisdom) : ¬ Aquinas.MoralCandidates.Adequate sought supplies joy :=
  Aquinas.MoralCandidates.unmet_desire_excludes desired (fun h => intelligible (range _ h))

/-- I-II.2.5 co. imports the Prima's argument for the intellectual
    soul's subsistence. The body receives life from the soul. These claims
    license a directional dependency under the stated sense of subsistence. -/
theorem dependence_of_the_living_body_does_not_reverse_for_a_subsistent_soul {E F : Type}
    (soul body : E) (bodily organBound operatesApart subsists : E → Prop)
    (knows : E → F → Prop) (needs : E → E → Prop)
    (range : ∀ f, knows soul f) (determinate : ∀ x, bodily x ∨ organBound x → ∃ f, ¬ knows x f)
    (exercise : ∀ x, ¬ organBound x → operatesApart x) (mode : ∀ x, operatesApart x → subsists x)
    (living : needs body soul) (independent : subsists soul → ¬ needs soul body) :
    subsists soul ∧ needs body soul ∧ ¬ needs soul body := by
  obtain ⟨_, subject⟩ := Aquinas.Prima.unrestricted_intellection_and_subsistence E F soul
    bodily organBound operatesApart subsists knows range determinate exercise mode
  exact ⟨subject, living, independent subject⟩

/-- I-II.2.6 co. Compare grasp of one singular in a sense act and the
    range of a universal under which arbitrarily many instances fall.
    This compares a single act of sense with extension of the concept. -/
theorem no_single_sensed_instance_exhausts_an_unbounded_concepts_extension (instanceSeen : Nat) :
    ∃ (sensed exemplifies : Nat → Prop), sensed instanceSeen ∧
      (∀ n, sensed n → n = instanceSeen) ∧ (∀ n, exemplifies n) ∧
      ∀ k, ∃ n, k < n ∧ exemplifies n ∧ ¬ sensed n := by
  refine ⟨fun n => n = instanceSeen, fun _ => True, rfl, fun _ h => h, fun _ => True.intro, ?_⟩
  intro k
  refine ⟨max k instanceSeen + 1, ?_, True.intro, ?_⟩
  · exact Nat.lt_succ_of_le (Nat.le_max_left k instanceSeen)
  · exact Ne.symm (Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_max_right k instanceSeen)))

end Aquinas.BodyAndPleasure
