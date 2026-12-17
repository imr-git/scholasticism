import Scholasticism.Aquinas.RaptureAndKnowledge

namespace Aquinas.SpeechAcrossLanguages

/-- II-II.176.1, co.. Aquinas reads the commission to teach every nation together with the gift providing intelligible speech to each hearer. -/
theorem a_universal_teaching_mission_requires_a_means_of_reaching_each_hearer
    {N L : Type}
    (understands speaks : N → L → Prop)
    (accessible : N → Prop)
    (communication : ∀ n, ∃ l, speaks n l ∧ understands n l)
    (accessRule : ∀ n l, speaks n l → understands n l → accessible n) :
    ∀ n, accessible n := by
  intro n
  obtain ⟨l, hs, hu⟩ := communication n
  exact accessRule n l hs hu

/-- II-II.176.2, co.. In Aquinas’s reading of First Corinthians intelligible prophetic instruction has an advantage over an utterance in a language the assembly does not understand. -/
theorem an_uninterpreted_utterance_can_fail_to_edify_its_hearer
    {S : Type}
    (speaksInTongue understands edified : S → Prop)
    (utterance : S)
    (newLanguage : speaksInTongue utterance)
    (noInterpretation : ¬ understands utterance)
    (instruction : ∀ s, edified s → understands s) :
    ¬ (∀ s, speaksInTongue s → edified s) := fun h => noInterpretation (instruction utterance (h utterance newLanguage))

end Aquinas.SpeechAcrossLanguages
