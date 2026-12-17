import Scholasticism.Aquinas.MoralDelight
import Scholasticism.Aquinas.MoralPassivity

namespace Aquinas.DelightInTheLordAndTheConsentOfTheWill

/-- I–II.31.4 s.c. Psalm 36:4 enjoins delight in the Lord. The possibility
of carrying out the precept and the faculty able to reach its object
are separate theological and psychological premises. -/
theorem the_command_to_delight_in_the_lord_requires_a_power_whose_object_can_be_god
    {G : Type} (god : G) (enjoined possible sensory intellectual : G → Prop)
    (psalm : enjoined god) (canObey : ∀ g, enjoined g → possible g)
    (faculties : ∀ g, possible g → sensory g ∨ intellectual g) (beyondSense : ¬ sensory god) :
    possible god ∧ intellectual god := by
  have p := canObey god psalm
  exact ⟨p, (faculties god p).resolve_left beyondSense⟩

/-- I–II.31.4 arg. 1, ad 1. Either read 'sensible' as apprehended, or
restrict the Rhetoric's definition to pleasures of sense. A pleasure of
contemplation with no organ falls within both proposed readings. -/
theorem a_contemplative_pleasure_is_consistent_with_both_readings_of_the_rhetoric :
    ∃ pleasure sensory apprehended : Bool → Prop,
      (∀ a, pleasure a → apprehended a) ∧
      (∀ a, pleasure a ∧ sensory a → apprehended a) ∧
      (pleasure false ∧ sensory false) ∧ (pleasure true ∧ ¬ sensory true) :=
  ⟨fun _ => True, fun a => a = false, fun _ => True, fun _ _ => trivial,
   fun _ _ => trivial, ⟨trivial, rfl⟩, ⟨trivial, by decide⟩⟩

/-- I–II.31.4 co., ad 2. The prior accounts of joy and organic alteration
jointly establish both positive and negative predicates of intellectual joy. -/
theorem a_will_at_rest_in_a_known_good_can_rejoice_without_a_proper_bodily_passion
    {A : Type} (known rests joy bodily organ strictPassion : A → Prop) (will sense : A)
    (attained : known will ∧ rests will) (consent : ∀ a, known a → rests a → joy a)
    (immaterial : ¬ organ will) (organicSense : organ sense)
    (body : ∀ a, bodily a → organ a) (strict : ∀ a, strictPassion a → organ a) :
    joy will ∧ ¬ bodily will ∧ ¬ strictPassion will := by
  have j := Aquinas.MoralDelight.joy_in_intellectual_appetite known rests joy bodily organ
    will attained consent immaterial body
  have p := Aquinas.MoralPassivity.proper_passion_requires_an_organic_change organ strictPassion
    will sense immaterial organicSense strict
  exact ⟨j.1, j.2, p.2⟩

/-- I–II.31.4 co. One can consent to a good one seeks before attaining it.
Augustine's common term for desire and gladness therefore cannot be
replaced indiscriminately by possession (Leonine VI p. 218, apparatus β). -/
theorem consent_in_desire_can_precede_attainment_while_consent_in_joy_includes_it :
    ∃ consents possesses seeks enjoys : Bool → Prop,
      (∀ t, seeks t ↔ consents t ∧ ¬ possesses t) ∧
      (∀ t, enjoys t ↔ consents t ∧ possesses t) ∧
      seeks false ∧ enjoys true ∧ ¬ (∀ t, consents t → possesses t) := by
  refine ⟨fun _ => True, fun t => t = true, fun t => t = false, fun t => t = true,
    ?_, ?_, rfl, rfl, ?_⟩
  · intro t; cases t <;> decide
  · intro t; cases t <;> decide
  · intro h; exact Bool.noConfusion (h false trivial)

/-- I–II.31.4 arg. 3, ad 3. Sharing bodily pleasure with animals and
intellectual rejoicing with angels does not identify the two powers in
one human subject. The witnesses here are modes of enjoyment. -/
theorem a_human_can_share_one_delight_with_an_animal_and_another_with_an_angel :
    ∃ human animal angel : Bool → Prop,
      (∀ k, animal k → human k) ∧ (∀ k, angel k → human k) ∧
      (∃ k, animal k ∧ ¬ angel k) ∧ (∃ k, angel k ∧ ¬ animal k) ∧
      ¬ (∀ k, human k → animal k) :=
  ⟨fun _ => True, fun k => k = false, fun k => k = true, fun _ _ => trivial,
    fun _ _ => trivial, ⟨false, rfl, by decide⟩, ⟨true, rfl, by decide⟩,
    fun h => Bool.noConfusion (h true trivial)⟩

/-- I–II.31.4 co. Application to a particular can move sense in the same
subject whose will responds to a rationally apprehended good. Neither
co-occurrence nor a common originating judgment identifies the responses. -/
theorem one_rational_judgment_can_move_two_powers_under_distinct_conditions
    {J : Type} (known applies wills senses : J → Prop) (part universal : J)
    (bothKnown : known part ∧ known universal) (appliesHere : applies part)
    (noParticular : ¬ applies universal) (willFrom : ∀ j, known j → wills j)
    (senseFrom : ∀ j, senses j ↔ known j ∧ applies j) :
    (wills part ∧ senses part) ∧ (wills universal ∧ ¬ senses universal) ∧ wills ≠ senses := by
  have hi := willFrom universal bothKnown.2
  have lo : ¬ senses universal := fun h => noParticular ((senseFrom _).mp h).2
  exact ⟨⟨willFrom _ bothKnown.1, (senseFrom _).mpr ⟨bothKnown.1, appliesHere⟩⟩,
    ⟨hi, lo⟩, fun eq => lo (eq ▸ hi)⟩

end Aquinas.DelightInTheLordAndTheConsentOfTheWill
