import Scholasticism.Lombard.AngelicInnocenceArguments

namespace Lombard.AngelicHope

/-- II.4, Augustine's proposed difference of revelation. If eventual
    perseverance is disclosed, the standing angel can be happy in hope.
    The inference does not require already possessing the promised end. -/
theorem revealed_perseverance_can_give_happiness_in_hope_before_fulfilment {A : Type}
    (a : A) (revealed certain happyInHope possesses : A → Prop)
    (knowledge : ∀ p, revealed p → certain p) (hope : ∀ p, certain p → happyInHope p)
    (awaiting : ¬ possesses a) :
    revealed a → happyInHope a ∧ ¬ possesses a :=
  fun h => ⟨hope a (knowledge a h), awaiting⟩

/-- II.4, the counterquestion. Innocence rules out a penal explanation
    of unequal disclosure. A stronger premise, that every withholding is
    penal, would be needed to infer disclosure from innocence alone. -/
theorem absence_of_punishment_does_not_alone_determine_disclosure :
    ∃ (guilty punished informed : Bool → Prop),
      (∀ p, punished p → guilty p) ∧ (∀ p, ¬ guilty p) ∧ informed true ∧ ¬ informed false :=
  ⟨fun _ => False, fun _ => False, fun x => x = true, fun _ h => h, fun _ h => h, rfl, Bool.noConfusion⟩

/-- II.4, the author's preferred reading. If neither class has assurance
    of its future and both are innocent, the common preconfirmation state
    has neither penal misery nor consummate beatitude. -/
theorem common_initial_uncertainty_yields_the_same_qualified_verdict_for_both_classes {A : Type}
    (standing fallen : A) (certain blessed guilty miserable : A → Prop)
    (noAnswer : ¬ certain standing ∧ ¬ certain fallen) (innocence : ¬ guilty standing ∧ ¬ guilty fallen)
    (assurance : ∀ p, blessed p → certain p) (penalty : ∀ p, miserable p → guilty p) :
    (¬ blessed standing ∧ ¬ miserable standing) ∧ (¬ blessed fallen ∧ ¬ miserable fallen) :=
  ⟨Lombard.an_uncertain_innocent_angel_lacks_full_beatitude_without_being_miserable standing
      certain blessed guilty miserable noAnswer.1 innocence.1 assurance penalty,
    Lombard.an_uncertain_innocent_angel_lacks_full_beatitude_without_being_miserable fallen
      certain blessed guilty miserable noAnswer.2 innocence.2 assurance penalty⟩

/-- II.4, three senses of completeness. An angel awaiting glory has
    what belongs to its present stage. Even a glorified creature with
    everything due to its nature can lack the further property of being
    the source from which every good proceeds. -/
theorem perfection_of_a_glorified_nature_does_not_entail_universal_sourcehood {F : Type}
    (future : F) (dueNow forGlory atCreation inGlory proceedsFromCreature : F → Prop)
    (stage : ∀ f, dueNow f → atCreation f) (due : forGlory future) (awaited : ¬ atCreation future)
    (confirmed : ∀ f, forGlory f → inGlory f) (derived : ∃ f, ¬ proceedsFromCreature f) :
    (∀ f, dueNow f → atCreation f) ∧ ¬ (∀ f, forGlory f → atCreation f) ∧
      (∀ f, forGlory f → inGlory f) ∧ ¬ (∀ f, proceedsFromCreature f) := by
  have grades := Lombard.present_completeness_for_a_stage_does_not_imply_glorified_completeness
    future dueNow forGlory atCreation stage due awaited
  obtain ⟨f, hf⟩ := derived
  exact ⟨grades.1, grades.2, confirmed, fun universal => hf (universal f)⟩

end Lombard.AngelicHope
