import Scholasticism.Lombard.BaptismAndTable
namespace Lombard

/-- IV.11.1, pl-l4d11c1-d1e115–128. Surviving sensible forms restrict the kind of change asserted. -/
theorem persistence_excludes_change_of_sensible_form {State Form : Type}
    (before after : State)
    (sensible : State → Form)
    (formalChange : State → State → Prop)
    (visible : sensible before = sensible after)
    (criterion : ∀ a b, formalChange a b → sensible a ≠ sensible b) :
    ¬ formalChange before after := by
  intro change
  exact criterion before after change visible

/-- IV.12.3, pl-l4d12c3-d1e121–140. The same whole is present in the distinct portions. -/
theorem whole_presence_is_shared_by_distinct_portions {Portion Body : Type}
    (left right : Portion)
    (christ : Body)
    (wholeAt : Portion → Body)
    (partition : left ≠ right)
    (first : wholeAt left = christ)
    (second : wholeAt right = christ) :
    ∃ a b, a ≠ b ∧ wholeAt a = wholeAt b := by
  exact ⟨left, right, partition, first.trans second.symm⟩

/-- IV.12.5, pl-l4d12c5-d1e118–151. The historical offering is the common referent of recurring memorials. -/
theorem distinct_memorials_can_commemorate_one_oblation {Rite Event : Type}
    (yesterday today : Rite)
    (passion : Event)
    (commemorates : Rite → Event)
    (recurrence : yesterday ≠ today)
    (yesterdayRef : commemorates yesterday = passion)
    (todayRef : commemorates today = passion) :
    ¬ (∀ a b, commemorates a = commemorates b → a = b) := by
  intro separates
  exact recurrence (separates yesterday today (yesterdayRef.trans todayRef.symm))

/-- IV.14 c.4. David supplies the counterinstance. SCTA pl-l4d14c4-d1e143, pl-l4d14c4-d1e149. -/
theorem davids_two_pardons_refute_a_once_only_rule {Occasion : Type}
    (first census : Occasion)
    (pardonedDavid : Occasion → Prop)
    (distinct : first ≠ census)
    (former : pardonedDavid first)
    (latter : pardonedDavid census) :
    ¬ (∀ a b, pardonedDavid a → pardonedDavid b → a = b) := by
  intro once
  exact distinct (once first census former latter)

/-- IV.15 c.7. Restitution is conditioned on ability. SCTA pl-l4d15c7-d1e195. -/
theorem retention_when_restitution_is_possible_defeats_penance {Good : Type}
    (debt : Good)
    (wronglyHeld canReturn restored : Good → Prop)
    (genuine : Prop)
    (held : wronglyHeld debt)
    (possible : canReturn debt)
    (refusal : ¬ restored debt)
    (restitution : genuine → ∀ g, wronglyHeld g → canReturn g → restored g) :
    ¬ genuine := by
  intro penance
  exact refusal (restitution penance debt held possible)

/-- IV.16 c.3. Continued hatred is a counterexample to a merely external criterion. SCTA pl-l4d16c3-d1e118. -/
theorem outward_performance_with_hatred_fails_satisfaction {Person : Type}
    (penitent : Person)
    (performs retainsHatred satisfied : Person → Prop)
    (appearance : performs penitent)
    (hatred : retainsHatred penitent)
    (amendment : ∀ p, satisfied p → ¬ retainsHatred p) :
    ∃ p, performs p ∧ ¬ satisfied p := by
  exact ⟨penitent, appearance, fun h => amendment penitent h hatred⟩

/-- IV.17.4, pl-l4d17c4-d1e128. The directed journey precedes arrival. -/
theorem lepers_cleansed_before_inspection_limit_temporal_necessity {Occasion : Type}
    (journey : Occasion)
    (cleansed seeking inspected : Occasion → Prop)
    (cure : cleansed journey)
    (command : seeking journey)
    (enRoute : ¬ inspected journey) :
    (∃ t, seeking t ∧ cleansed t) ∧ ¬ (∀ t, cleansed t → inspected t) := by
  exact ⟨⟨journey, command, cure⟩, fun h => enRoute (h journey cure)⟩

/-- IV.18. Divine judgment remains true in cases of mistaken ecclesial binding. SCTA pl-l4d18c6-d1e118, pl-l4d18c6-d1e133, pl-l4d18c7-d1e115, pl-l4d18c7-d1e121, pl-l4d18c7-d1e124, pl-l4d18c7-d1e128. -/
theorem mistaken_human_binding_does_not_determine_divine_judgment {Person : Type}
    (penitent : Person)
    (humanBound divinelyBound trulyBound : Person → Prop)
    (sentence : humanBound penitent)
    (truth : ¬ trulyBound penitent)
    (justJudge : ∀ p, divinelyBound p → trulyBound p) :
    ¬ (∀ p, humanBound p → divinelyBound p) := by
  intro follows
  exact truth (justJudge penitent (follows penitent sentence))

/-- IV.19 c.2. Caiaphas separates office from personal merit. SCTA pl-l4d19c2-d1e115. -/
theorem caiaphas_refutes_inference_from_gift_to_merit {Person : Type}
    (caiaphas : Person)
    (prophesies goodLife highPriest : Person → Prop)
    (office : highPriest caiaphas)
    (utterance : prophesies caiaphas)
    (life : ¬ goodLife caiaphas) :
    ¬ (∀ p, highPriest p → prophesies p → goodLife p) := by
  intro merits
  exact life (merits caiaphas office utterance)

/-- IV.20 c.2. Distinguishing outward incompletion from unpaid debt. SCTA pl-l4d20c1-d1e182, pl-l4d20c2-d1e118, pl-l4d20c2-d1e128, pl-l4d20c3-d1e115, pl-l4d20c3-d1e118. -/
theorem sufficient_contrition_excludes_further_purgation_for_that_debt {Person : Type}
    (dying : Person)
    (outwardComplete contritionSuffices debtRemains furtherPenalty : Person → Prop)
    (death : ¬ outwardComplete dying)
    (sorrow : contritionSuffices dying)
    (satisfaction : ∀ p, contritionSuffices p → ¬ debtRemains p)
    (penalty : ∀ p, furtherPenalty p → debtRemains p) :
    ∃ p, ¬ outwardComplete p ∧ ¬ furtherPenalty p := by
  exact ⟨dying, death, fun h => satisfaction dying sorrow (penalty dying h)⟩

/-- IV.13 c.2, SCTA pl-l4d13c2-d1e143. Augustine’s definition considers both originating and following a false and new opinion for a temporal advantage. -/
theorem following_a_new_false_opinion_for_advantage_satisfies_the_quoted_definition_without_inventing_it {Person : Type}
    (disciple : Person)
    (invents follows falseNew seeksGain underDefinition : Person → Prop)
    (criterion : ∀ p, underDefinition p ↔ falseNew p ∧ seeksGain p ∧ (invents p ∨ follows p))
    (opinion : falseNew disciple)
    (motive : seeksGain disciple)
    (adherence : follows disciple)
    (otherAuthor : ¬ invents disciple) :
    underDefinition disciple ∧ ¬ (∀ p, underDefinition p → invents p) := by
  have classified := (criterion disciple).2 ⟨opinion, motive, Or.inr adherence⟩
  exact ⟨classified, fun authorship => otherAuthor (authorship disciple classified)⟩

end Lombard
