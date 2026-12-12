import Scholasticism.Aquinas.EmbodimentAndHappiness

namespace Aquinas.PaulsWishToDepartAndTheTimeOfTheReward

/-- I–II.4.5 co. The wish itself is compatible with presence at a later stage. Aquinas’s commentary explicitly calls the wish vain on the deferred interpretation. -/
theorem a_wish_for_presence_alone_does_not_date_its_fulfilment
    : ∃ wishes present : Bool → Prop,
      wishes false ∧ wishes true ∧ ¬ present false ∧ present true := by
  exact ⟨fun _ => True, fun stage => stage = true, True.intro, True.intro, by decide, rfl⟩

/-- I–II.4.5 co. The commentary on 2 Corinthians supplies the bridge from Paul’s wish to actual presence. The prior argument on faith and vision can then be used. -/
theorem the_nonvain_desire_to_depart_and_be_present_excludes_deferral_on_aquinass_reading
    {P : Type} (p : P) (separated warrantedHope present faithAlone sees viaImage needsBody : P → Prop)
    (holy : ∀ x, separated x → warrantedHope x)
    (unfulfilled : ∀ x, separated x → ¬ present x → ¬ warrantedHope x)
    (away : ∀ x, faithAlone x → ¬ present x) (modes : ∀ x, faithAlone x ∨ sees x)
    (saint : separated p) (medium : ∀ x, needsBody x → viaImage x)
    (essence : ∀ x, sees x → ¬ viaImage x) : present p ∧ sees p ∧ ¬ needsBody p := by
  have attained (x : P) (h : separated x) : present x := Classical.byContradiction
    (fun missing => unfulfilled x h missing (holy x h))
  have result := Aquinas.EmbodimentAndHappiness.pauline_presence_and_the_exclusion_of_images_distinguish_the_two_grounds_for_separated_vision
    p separated present faithAlone sees viaImage needsBody attained away modes saint medium essence
  exact ⟨attained _ saint, result.1, result.2.1⟩

end Aquinas.PaulsWishToDepartAndTheTimeOfTheReward
