import Scholasticism.Aquinas.OrderOfEnds

namespace Aquinas.AttainmentOfTheEnd

/-- I-II.1.6 arg. 1 and ad 1. Enjoyment and rest can belong to the
    player's own good even when play produces no external work. -/
theorem play_can_serve_the_players_completion_without_an_external_product {A G : Type}
    (play : A) (last : G) (enjoyment rest : G → Prop) (gives : A → G → Prop)
    (within : G → G → Prop) (makesProduct : A → Prop)
    (benefit : ∃ g, gives play g ∧ (enjoyment g ∨ rest g))
    (ownGood : ∀ g, enjoyment g ∨ rest g → within g last) (leisure : ¬ makesProduct play) :
    (∃ g, gives play g ∧ within g last) ∧ ¬ makesProduct play := by
  obtain ⟨g, h, good⟩ := benefit
  exact ⟨⟨g, h, ownGood g good⟩, leisure⟩

/-- I-II.1.6 arg. 2 and ad 2. Being chosen for its own sake can
    belong to a speculative activity whose perfection still belongs to
    a larger good. Only an exhaustive good meets the complete-good test. -/
theorem a_science_can_be_sought_for_itself_and_belong_to_a_more_complete_good {G : Type}
    (science last further : G) (forItself desired : G → Prop) (within : G → G → Prop)
    (intrinsic : forItself science) (constituent : within science last) (also : desired further)
    (scope : ∀ x, desired x → within x last) (incomplete : ¬ within further science) :
    forItself science ∧ within science last ∧ science ≠ last :=
  ⟨intrinsic, constituent, fun eq => incomplete (eq ▸ scope further also)⟩

/-- I-II.1.6 arg. 3 and ad 3. An initial destination can continue to
    direct every step on a route without being consciously represented
    at every step. Continuity of intention is an explicit premise. -/
theorem the_force_of_a_first_intention_can_continue_without_renewed_attention {G : Type}
    (last : G) (directed attends : Nat → G → Prop) (initial : directed 0 last)
    (continues : ∀ n, directed n last → directed (n+1) last)
    (distraction : ∃ n, ¬ attends n last) :
    (∀ n, directed n last) ∧ ∃ n, directed n last ∧ ¬ attends n last := by
  have all : ∀ n, directed n last := Nat.rec initial continues
  obtain ⟨n, absent⟩ := distraction
  exact ⟨all, n, all n, absent⟩

/-- I-II.1.6 s.c. Augustine distinguishes what is loved on account of
    the end from what is loved for itself. This does not turn every
    particular good into a good loved solely as an instrument. -/
theorem augustines_distinction_includes_the_end_itself_in_the_scope_of_desire {G : Type}
    (last : G) (desired : G → Prop) (forSake : G → G → Prop)
    (others : ∀ x, desired x → x ≠ last → forSake x last) (itself : forSake last last) :
    ∀ x, desired x → forSake x last := by
  intro x h
  by_cases eq : x = last
  · exact eq ▸ itself
  · exact others x h eq

/-- I-II.1.6 co. The first route uses the ordering of an incipient
    perfection to its consummation. The second uses the dependence of
    a secondary appetible's power to move upon the first appetible. -/
theorem the_perfection_and_mover_arguments_both_reach_the_end {G : Type}
    (last : G) (desired incipient moves : G → Prop) (forSake depends : G → G → Prop)
    (goods : ∀ x, desired x → x = last ∨ incipient x)
    (completion : ∀ x, incipient x → forSake x last) (itself : forSake last last)
    (secondary : ∀ x, moves x → x ≠ last → depends x last)
    (direction : ∀ x, depends x last → forSake x last) :
    (∀ x, desired x → forSake x last) ∧ ∀ x, moves x → forSake x last := by
  constructor
  · intro x h
    exact Aquinas.MoralLastEnd.every_desire_for_last_end last desired incipient forSake goods completion itself h
  · intro x hm
    by_cases eq : x = last
    · exact eq ▸ itself
    · exact direction _ (secondary x hm eq)

/-- I-II.1.7 arg. 1 and ad 1. Sin can be a preference for an apparent
    completion in place of the true good, retaining the intention to
    find completion while missing the object in which it is found. -/
theorem an_erroneous_choice_can_preserve_the_aim_at_fulfilment {P G : Type}
    (p : P) (real : G) (chosen : P → G) (takesAsComplete : P → G → Prop) (fulfils : G → Prop)
    (aim : takesAsComplete p (chosen p)) (reality : fulfils real)
    (error : ¬ fulfils (chosen p)) :
    (∃ x, takesAsComplete p x) ∧ chosen p ≠ real ∧ ¬ fulfils (chosen p) :=
  ⟨⟨chosen p, aim⟩, fun eq => error (eq ▸ reality), error⟩

/-- I-II.1.7 arg. 2 and ad 2. Different concrete pursuits may guide
    different ways of life under the one formal aspect of fulfilment. -/
theorem agreement_in_aim_can_accompany_distinct_ways_of_life {P G A L : Type}
    (p q : P) (wealth pleasure : G) (chosen : P → G) (aspect : P → G → A) (complete : A)
    (life : P → L) (shared : ∀ x, aspect x (chosen x) = complete)
    (rich : chosen p = wealth) (enjoys : chosen q = pleasure) (different : wealth ≠ pleasure)
    (policy : ∀ x y, life x = life y → chosen x = chosen y) :
    aspect p (chosen p) = aspect q (chosen q) ∧ life p ≠ life q := by
  obtain ⟨one, two⟩ := Aquinas.MoralLastEnd.common_aspect_different_objects chosen aspect complete shared rich enjoys different
  exact ⟨one, fun eq => two (policy _ _ eq)⟩

/-- I-II.1.7 arg. 3 and ad 3. Acts with distinct particular subjects
    can derive from the same kind of nature as principle of action. -/
theorem distinct_agents_can_perform_singular_acts_from_one_natural_principle {A P N : Type}
    (a b : A) (agent : A → P) (nature : P → N) (human : N)
    (apart : agent a ≠ agent b) (na : nature (agent a) = human) (nb : nature (agent b) = human) :
    a ≠ b ∧ nature (agent a) = nature (agent b) :=
  ⟨fun eq => apart (congrArg agent eq), na.trans nb.symm⟩

/-- I-II.1.7 s.c. Augustine's universal desire for beatitude is a
    claim about what each seeks under the description of happiness. A
    common description does not impose a single choice of an object. -/
theorem universal_desire_for_happiness_is_consistent_with_incompatible_identifications :
    ∃ (identified : Bool → Bool) (asHappiness : Bool → Bool → Prop),
      (∀ p, asHappiness p (identified p)) ∧ identified false ≠ identified true :=
  ⟨id, Eq, fun _ => rfl, by decide⟩

/-- I-II.1.7 co. Bare agreement or disagreement of preferences cannot
    select the best candidate. Aquinas's appeal to a well-disposed
    appetite requires an independent premise about its reliability. -/
theorem fixed_preferences_allow_opposite_rankings_until_a_standard_of_disposition_is_given :
    ∃ (chosen : Bool → Bool) (preferred₁ preferred₂ : Bool → Prop),
      chosen false ≠ chosen true ∧ preferred₁ (chosen false) ∧ ¬ preferred₂ (chosen false) ∧
      preferred₂ (chosen true) ∧ ¬ preferred₁ (chosen true) :=
  ⟨id, fun g => g = false, fun g => g = true, by decide, rfl, by decide, rfl, by decide⟩

theorem a_well_disposed_appetite_selects_the_best_under_the_calibration_premise {P G : Type}
    (p : P) (chosen : P → G) (wellDisposed : P → Prop) (better : G → G → Prop)
    (standard : ∀ x, wellDisposed x → ∀ g, ¬ better g (chosen x)) (healthy : wellDisposed p) :
    ¬ ∃ g, better g (chosen p) :=
  fun ⟨g, exceeds⟩ => standard p healthy g exceeds

/-- I-II.1.8 arg. 1. A common efficient beginning warrants a common
    terminal object under the additional correspondence principle. -/
theorem a_common_first_principle_gives_a_common_end_under_the_correspondence_premise {B G : Type}
    (source goal : B → G) (g : G) (first : ∀ b, source b = g)
    (correspondence : ∀ b, goal b = source b) :
    ∀ a b, goal a = goal b := by
  have shared := fun x => (correspondence x).trans (first x)
  exact fun a b => (shared a).trans (shared b).symm

/-- I-II.1.8 arg. 2 and co. The universal return in Dionysius
    concerns the object. Augustine's restriction of fruition concerns
    what a rational creature may enjoy for its own sake. -/
theorem universal_return_and_exclusive_fruition_can_have_one_object {B G : Type}
    (g : G) (goal : B → G) (enjoysForItself : B → G → Prop)
    (dionysius : ∀ x, goal x = g) (augustine : ∀ x y, enjoysForItself x y → y = g) :
    ∀ x y, enjoysForItself x y → y = goal x :=
  fun x y h => (augustine x y h).trans (dionysius x).symm

/-- I-II.1.8 arg. 3 and s.c. The object common to all ends is also
    the adequate object of rational will. Neither universality makes
    every subject capable of the knowing and loving of beatitude. -/
theorem sharing_the_object_of_finality_does_not_confer_rational_fruition {B G : Type}
    (g : G) (lastObject : B → G) (rational knowsAndLoves : B → Prop)
    (creation : ∀ b, lastObject b = g) (mode : ∀ b, knowsAndLoves b → rational b)
    (human other : B) (reaches : knowsAndLoves human) (irrational : ¬ rational other) :
    knowsAndLoves human ∧ ∃ b, lastObject b = lastObject human ∧ ¬ knowsAndLoves b := by
  obtain ⟨same, actual, excluded⟩ := Aquinas.MoralLastEnd.common_object_distinct_attainment
    g lastObject rational knowsAndLoves creation mode reaches irrational
  exact ⟨actual, other, same.symm, excluded⟩

/-- I-II.1.8 co. A determinate place and being in it, or money and its
    possession, exemplify the difference between the thing and its
    attainment. A change of possession need not change the thing sought. -/
theorem the_thing_sought_can_be_constant_while_its_attainment_varies :
    ∃ (objectOf : Bool → Unit) (attains : Bool → Unit → Prop),
      objectOf false = objectOf true ∧ ¬ attains false (objectOf false) ∧ attains true (objectOf true) :=
  ⟨fun _ => (), fun t _ => t = true, rfl, by decide, rfl⟩

/-- I-II.1.8 co. Being, living or sensing can give a nonrational
    creature a finite likeness of the first good. This weaker mode of
    participation coexists with exclusion from knowledge and love of God. -/
theorem a_nonrational_creature_can_participate_by_likeness_without_intellectual_fruition {B G : Type}
    (x : B) (g : G) (created rational : B → Prop) (completion : B → G)
    (likeness : G → G → Prop) (fruition : B → Prop) (hasBeing : created x)
    (participation : ∀ b, created b → likeness (completion b) g)
    (intellectual : ∀ b, fruition b → rational b) (nonrational : ¬ rational x) :
    (∃ f, likeness f g) ∧ ¬ fruition x :=
  ⟨⟨completion x, participation x hasBeing⟩, fun h => nonrational (intellectual x h)⟩

end Aquinas.AttainmentOfTheEnd
