import Scholasticism.Aquinas.SenseAndBeatitude

namespace Aquinas.AugustineOnTheGiftOfBodilyHealthAndJoyInTruth

/-- I–II.3.3 co. Augustine to Dioscorus 118.3.14. Both the soul’s priority and a priority principle about a giver of blessed life or a part of it are premises of this argument. -/
theorem augustines_priority_of_the_giver_excludes_a_bodily_source_even_for_a_part_of_beatitude
    {S G : Type} (body soul : S) (rank : S → Nat) (wholeOrPart : G → Prop)
    (gives : S → S → G → Prop) (superior : rank body < rank soul)
    (giver : ∀ s r g, wholeOrPart g → gives s r g → rank r < rank s) :
    ∀ g, wholeOrPart g → ¬ gives body soul g := by
  intro g relevant bestows
  exact Nat.lt_irrefl _ (Nat.lt_trans superior (giver _ _ _ relevant bestows))

/-- I–II.3.3 co. Augustine describes incorruptible health. Aquinas applies the overflow to the perfection of sensory operations. The positive inference uses a premise connecting those two goods. -/
theorem perfect_health_and_the_exercise_of_the_senses_require_a_connecting_premise
    {P : Type} (risen united health sensory depends : P → Prop) (person : P)
    (raised : risen person) (union : united person)
    (letter : ∀ p, risen p → united p → health p)
    (exercise : ∀ p, risen p → health p → sensory p)
    (direct : ∀ p, risen p → united p → ¬ depends p) :
    health person ∧ sensory person ∧ ¬ depends person := by
  obtain ⟨senses, free, _⟩ :=
    Aquinas.SenseAndBeatitude.bodily_perfection_at_the_resurrection_can_be_a_consequence_of_union
      risen united sensory depends person raised union
      (fun p r u => exercise p r (letter p r u)) direct
  exact ⟨letter _ raised union, senses, free⟩

/-- I–II.3.4 co. In Confessions X.23.33–34 the preference for rejoicing in truth coexists with hostility when truth discloses a person’s error. The former does not entail accepting every correction. -/
theorem preferring_to_rejoice_in_truth_can_coexist_with_disliking_a_true_correction
    {P T : Type} (person : P) (illumination reproof : T)
    (trueReport : T → Prop) (welcomes : P → T → Prop) (prefersTruth : P → Prop)
    (preference : prefersTruth person) (light : trueReport illumination)
    (correction : trueReport reproof) (likes : welcomes person illumination)
    (dislikes : ¬ welcomes person reproof) :
    illumination ≠ reproof ∧ trueReport illumination ∧ trueReport reproof ∧
      ¬ (∀ p, prefersTruth p → ∀ t, trueReport t → welcomes p t) :=
  ⟨fun eq => dislikes (eq ▸ likes), light, correction,
    fun predicts => dislikes (predicts _ preference _ correction)⟩

end Aquinas.AugustineOnTheGiftOfBodilyHealthAndJoyInTruth
