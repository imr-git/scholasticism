import Scholasticism.Aquinas.MoralFearObjects

namespace Aquinas.DeliberatingAboutDelay

/-- A privation of life has a natural good as its term whether its cause
is natural or comes from another's agency. Only one case meets both
senses of "evil of nature." -/
theorem the_good_lost_does_not_determine_whether_loss_comes_from_a_natural_cause
    {E : Type} (aging persecution : E) (deprivesLife naturalOrigin evilForNature : E → Prop)
    (loss : deprivesLife aging ∧ deprivesLife persecution)
    (source : naturalOrigin aging ∧ ¬ naturalOrigin persecution) (privation : ∀ e, deprivesLife e → evilForNature e) :
    (evilForNature aging ∧ naturalOrigin aging) ∧ (evilForNature persecution ∧ ¬ naturalOrigin persecution) ∧
      ¬ (∀ e, evilForNature e → naturalOrigin e) := by
  have second := privation persecution loss.2
  exact ⟨⟨privation aging loss.1,source.1⟩,⟨second,source.2⟩,fun all => source.2 (all persecution second)⟩

/-- Everyone can know death will come without the threat being equally
vivid on every occasion. The remote case here takes the branch in
which fear subsides altogether; Aquinas also allows diminished fear. -/
theorem the_same_knowledge_of_mortality_can_accompany_two_different_responses_to_death
    {P : Type} (remote imminent : P) (knows seesNear hopes fears : P → Prop)
    (know : knows remote ∧ knows imminent) (far : ¬ seesNear remote)
    (close : seesNear imminent ∧ hopes imminent) (need : ∀ x, fears x → seesNear x)
    (response : ∀ x, seesNear x → hopes x → fears x) :
    (knows remote ∧ ¬ fears remote) ∧ (knows imminent ∧ fears imminent) ∧ ¬ (∀ x, knows x → fears x) := by
  have quiet := MoralFearObjects.natural_death_when_it_seems_remote knows seesNear fears remote know.1 far need
  exact ⟨quiet, ⟨know.2,response imminent close.1 close.2⟩, fun all => quiet.2 (all remote quiet.1)⟩

/-- A necessary outcome can be judged as already present and lose
the aspect of a feared future. This concerns appraisal; the event
itself may still be future under either description. -/
theorem two_future_near_evils_can_differ_in_whether_escape_still_appears_possible
    {O : Type} (openCase settled : O) (future near seenPresent hope feared : O → Prop)
    (when_ : future openCase ∧ future settled) (approach : near openCase ∧ near settled)
    (open_ : hope openCase) (settled_ : seenPresent settled)
    (affect : ∀ e, near e → hope e → feared e) (closed : ∀ e, seenPresent e → ¬ feared e) :
    (future openCase ∧ near openCase ∧ feared openCase) ∧ (future settled ∧ near settled ∧ ¬ feared settled) ∧
      ¬ (∀ e, future e → near e → feared e) := by
  have finished := closed settled settled_
  exact ⟨⟨when_.1,approach.1,affect openCase approach.1 open_⟩, ⟨when_.2,approach.2,finished⟩,
    fun all => finished (all settled when_.2 approach.2)⟩

/-- If every available course ends in death, prolonging life can still
fall within deliberation. The pair of times exhibits the distinction
between averting death at a given time and averting it for all time. -/
theorem a_choice_that_delays_death_can_leave_death_eventual_under_every_available_course
    {C : Type} (ordinary remedy : C) (arrival : C → Nat) (later : arrival ordinary < arrival remedy) :
    let hasDiedBy := fun course t => arrival course ≤ t
    (∀ course, ∃ t, hasDiedBy course t) ∧
    (hasDiedBy ordinary (arrival ordinary) ∧ ¬ hasDiedBy remedy (arrival ordinary)) ∧
    ¬ (∃ course, ∀ t, ¬ hasDiedBy course t) := by
  refine ⟨fun c => ⟨arrival c,Nat.le_refl _⟩,⟨Nat.le_refl _,Nat.not_le_of_gt later⟩,?_⟩
  intro possible
  obtain ⟨c,never⟩ := possible
  exact never (arrival c) (Nat.le_refl _)

/-- Aquinas assigns the production of a natural defect to universal
nature and resistance to the particular thing. In this comparison
the dispositions need not belong to one subject under one account. -/
theorem what_is_produced_in_the_universal_order_can_be_resisted_by_a_particular_living_thing
    {S E : Type} (order organism : S) (death : E) (produces resists : S → E → Prop)
    (course : produces order death) (inclination : resists organism death)
    (opposition : ∀ x e, resists x e → ¬ produces x e) :
    order ≠ organism ∧ (produces order death ∧ resists organism death) ∧
      ¬ (∀ s e, produces s e → ∀ t, ¬ resists t e) := by
  exact ⟨fun eq => opposition organism death inclination (eq ▸ course), ⟨course,inclination⟩,
    fun all => all order death course organism inclination⟩

/-- "Little or no fear" allows two different remote responses. The natural
numbers merely witness three ordered degrees, without assigning a scale
to Aquinas's text. -/
theorem remoteness_can_allow_a_lesser_fear_without_entailing_its_absence :
    ∃ none slight near : Nat, none = 0 ∧ 0 < slight ∧ slight < near ∧
      ¬ (∀ intensity, intensity < near → intensity = none) := by
  exact ⟨0,1,2,rfl,by decide,by decide,fun all => (by decide : (1 : Nat) ≠ 0) (all 1 (by decide))⟩

/-- The particular creature's preservation gives one threatened good for
two movements at different times. Prior fear and sorrow at an actual
loss can have that good in common. -/
theorem an_organisms_resistance_to_one_loss_can_ground_fear_before_its_arrival_and_sorrow_afterward
    {T : Type} (before afterward : T) (present impending fears grieves : T → Prop)
    (approach : impending before ∧ ¬ present before) (loss : present afterward)
    (prospect : ∀ t, impending t → fears t) (suffering : ∀ t, present t → grieves t) :
    (fears before ∧ ¬ present before) ∧ (present afterward ∧ grieves afterward) ∧ before ≠ afterward := by
  exact ⟨⟨prospect before approach.1,approach.2⟩,⟨loss,suffering afterward loss⟩,fun eq => approach.2 (eq.symm ▸ loss)⟩

end Aquinas.DeliberatingAboutDelay
