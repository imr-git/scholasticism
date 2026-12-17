import Scholasticism.Aquinas.MoralPassivity
import Scholasticism.Aquinas.VitalPowers

namespace Aquinas.TheObjectAndTheChangingOrgan

/-- I–II.22.2 arg. 1 and ad 1. The measure follows distance from perfection in a comparison of potency or defect. Priority in the sequence of the two powers does not reverse the direction of that measure. -/
theorem priority_in_apprehending_is_consistent_with_a_greater_degree_of_passivity_in_appetite {Power : Type}
    (knowing desiring : Power)
    (prior : Power → Power → Prop)
    (distance passivity : Power → Nat)
    (precedes : prior knowing desiring)
    (further : distance knowing < distance desiring)
    (defectiveOrder : ∀ x y, distance x < distance y → passivity x < passivity y) :
    passivity knowing < passivity desiring ∧ ¬ (∀ x y, prior x y → passivity y ≤ passivity x) := by
  have less := defectiveOrder _ _ further
  exact ⟨less, fun claim => (Nat.not_le_of_lt less) (claim _ _ precedes)⟩

/-- I–II.22.2 arg. 2, co. and ad 2. A power is moved by the good and initiates another action toward the good. Active and passive here involve different relations. -/
theorem the_appetitive_power_can_initiate_external_action_precisely_because_it_is_drawn_to_an_object {Good Power : Type}
    (appetite knowledge : Power)
    (thing : Good)
    (approaches holdsLikeness pursuesExternally : Power → Good → Prop)
    (showsPassivity : Power → Prop)
    (desire : approaches appetite thing)
    (cognition : holdsLikeness knowledge thing)
    (attraction : ∀ f g, approaches f g → showsPassivity f)
    (execution : ∀ f g, approaches f g → pursuesExternally f g) :
    (showsPassivity appetite ∧ pursuesExternally appetite thing) ∧ holdsLikeness knowledge thing ∧ ¬ (∀ f g, pursuesExternally f g → ¬ showsPassivity f) := by
  have grounds := Aquinas.MoralPassivity.appetite_is_drawn_to_the_thing_itself approaches holdsLikeness showsPassivity appetite knowledge thing desire cognition attraction
  have acts := execution _ _ desire
  exact ⟨⟨grounds.1, acts⟩, grounds.2, fun exclusive => exclusive _ _ acts grounds.1⟩

/-- I–II.22.2 arg. 3, ad 3 and I.78.3. An eye can receive color intentionally without acquiring the painted surface’s color. Conversely, a warmed stone need not sense heat. These cases separate alteration and intentional reception in both directions. -/
theorem a_common_bodily_organ_does_not_make_every_natural_alteration_an_act_of_sense {Bearer : Type}
    (eye stone : Bearer)
    (colored receivesColor warmed receivesHeat sensesHeat : Bearer → Prop)
    (sight : receivesColor eye)
    (noPigment : ¬ colored eye)
    (heat : warmed stone)
    (inanimate : ¬ receivesHeat stone)
    (perception : ∀ x, sensesHeat x → receivesHeat x) :
    (∃ x, receivesColor x ∧ ¬ colored x) ∧ (∃ x, warmed x ∧ ¬ sensesHeat x) ∧ ¬ (∀ x, warmed x → sensesHeat x) := by
  obtain ⟨changed, noSense⟩ := Aquinas.Prima.incidental_heating_does_not_amount_to_sensing_heat Bearer stone warmed receivesHeat sensesHeat heat inanimate perception
  exact ⟨⟨_, sight, noPigment⟩, ⟨_, changed, noSense⟩, fun claim => noSense (claim _ changed)⟩

/-- I–II.22.2 arg. 3 and ad 3. Ordinary sight and exhausting sight vary in natural alteration. The bodily side of sensitive anger belongs instead to Aquinas’s definition of the passion. -/
theorem fatigue_from_intense_vision_and_the_organic_change_in_anger_have_different_roles {Episode : Type}
    (ordinary intense angry : Episode)
    (sees angers altered : Episode → Prop)
    (usual : sees ordinary ∧ ¬ altered ordinary)
    (strain : sees intense ∧ altered intense)
    (anger : angers angry)
    (materialAccount : ∀ a, angers a → altered a) :
    (∃ a, sees a ∧ altered a) ∧ ¬ (∀ a, sees a → altered a) ∧ altered angry ∧ (∀ a, angers a → altered a) := by
  exact ⟨⟨_, strain⟩, fun allSight => usual.2 (allSight _ usual.1), materialAccount _ anger, materialAccount⟩

/-- I–II.22.2 s.c. Augustine reports more than one Latin name for these movements. The terminological inference to their faculty needs the separate claim that the affections as such belong to appetite. -/
theorem several_latin_names_for_the_same_movements_support_the_attribution_of_passions_to_appetite {Movement Name : Type}
    (episode : Movement)
    (disturbance affection passion : Name)
    (names : Name → Movement → Prop)
    (appetitive : Movement → Prop)
    (ciceronian : names disturbance episode)
    (affective : names affection episode)
    (sameMovements : ∀ m, names passion m ↔ names affection m)
    (faculty : ∀ m, names affection m → appetitive m) :
    (names disturbance episode ∧ names affection episode ∧ names passion episode) ∧ (∀ m, names passion m → appetitive m) := by
  exact ⟨⟨ciceronian, affective, (sameMovements _).mpr affective⟩, fun m hm => faculty _ ((sameMovements m).mp hm)⟩

end Aquinas.TheObjectAndTheChangingOrgan
