import Scholasticism.Aquinas.ExternalSuggestionAndFaithFromHearing

namespace Aquinas.TheFastAndTheOrderOfTheEvangelists

/-- III.41.3, arg. 1. The objection recalls the earlier rejection of habitual austerity and cites the forty days as an extreme case. Its force depends on equating a single fast and the permanent mode of living discussed in III.40. -/
theorem excluding_a_permanently_austere_regimen_does_not_by_itself_exclude_a_particular_fast
    {T : Type}
    (desert commonMeal : T)
    (fasts : T → Prop)
    (during : fasts desert)
    (later : ¬ fasts commonMeal) :
    (¬ (∀ t, fasts t)) ∧ (∃ t, fasts t) := ⟨fun all => later (all _),⟨desert,during⟩⟩

/-- III.41.3, ad 1. The answer invokes Acts 1 and Paul’s self-discipline. III.40.2 distinguished the preparatory desert and the public table. Here that ordering explains why later accommodation to the hearers leaves room for the earlier severity. -/
theorem a_preparatory_fast_can_be_completed_before_the_common_life_of_preaching
    {T : Type}
    (desert table : T)
    (earlier : T → T → Prop)
    (prepared communicates fasts : T → Prop)
    (completed : T → T → Prop)
    (orderOfLife : earlier desert table)
    (preparation : prepared desert)
    (publicMeal : communicates table)
    (vocation : ∀ s t, completed s t ↔ earlier s t ∧ prepared s ∧ communicates t)
    (initial : fasts desert)
    (later : ¬ fasts table) :
    (completed desert table ∧ fasts desert) ∧ ¬ (∀ t, fasts t) := ⟨⟨Aquinas.ContemplationAndThePublicLifeOfChrist.the_prior_desert_fast_and_later_table_fellowship_can_complete_successive_parts_of_one_teaching_life desert table earlier prepared communicates completed orderOfLife preparation publicMeal vocation,initial⟩,fun all => later (all table)⟩

/-- III.41.3, arg. 2. The objector reads Mark’s coordination as contemporaneity with the fast. When the trial referred to by Mark is also identified with the narrated trial in Matthew, the dates would coincide. -/
theorem a_contemporaneous_reading_of_mark_would_exclude_an_exclusively_subsequent_trial_if_the_events_were_identical
    {E : Type}
    (markTrial matthewTrial : E)
    (duringFast : E → Prop)
    (coordination : duringFast markTrial)
    (identification : markTrial = matthewTrial) :
    duringFast matthewTrial := identification ▸ coordination

/-- III.41.3, ad 2. Aquinas gives a consecutive reading of Mark and an alternative attributed to Bede. In the second, other trials may have taken place during the fast, whereas the publicly narrated episodes come after it. The proof states this possibility conditionally. -/
theorem bedes_reading_can_distinguish_a_trial_during_the_fast_from_the_narrated_encounters_after_it
    {E : Type}
    (other narrated : E)
    (duringFast afterFast : E → Prop)
    (possibleHistory : duringFast other)
    (matthew : afterFast narrated)
    (successive : ∀ e, afterFast e → ¬ duringFast e) :
    (∃ e, duringFast e) ∧ (∃ e, afterFast e) ∧ other ≠ narrated := ⟨⟨other,possibleHistory⟩,⟨narrated,matthew⟩,fun eq => successive _ matthew (eq ▸ possibleHistory)⟩

/-- III.41.3, arg. 3. The objection compares Luke’s indication of a later return with the one recorded fast. Equal requirements for the two occasions are an additional premise. With it, the absence of a fast at a later occasion would exclude the earlier one. -/
theorem an_unrecorded_second_preparatory_fast_counts_against_the_first_only_if_all_encounters_require_the_same_preparation
    {E : Type}
    (desert passion : E)
    (prefacedByFast : E → Prop)
    (later : ¬ prefacedByFast passion)
    (uniformity : prefacedByFast desert → prefacedByFast passion) :
    ¬ prefacedByFast desert := fun h => later (uniformity h)

/-- III.41.3, ad 3. Ambrose interprets the return as an open confrontation in the Passion. Aquinas can still speak by analogy of a trial involving sorrow and hatred there. Common opposition need not fix the same form of trial or preparation. -/
theorem the_return_at_the_passion_may_share_opposition_with_the_desert_while_differing_in_form
    {E : Type}
    (desert passion : E)
    (opposed openConflict : E → Prop)
    (earlier : opposed desert ∧ ¬ openConflict desert)
    (later : opposed passion ∧ openConflict passion) :
    (opposed desert ∧ opposed passion) ∧ ¬ (∀ e, opposed e → openConflict e) := ⟨⟨earlier.1,later.1⟩,fun all => earlier.2 (all _ earlier.1)⟩

/-- III.41.3, s. c.. Matthew 4:2–3 orders the end of the fast, the ensuing hunger and the approach. Transitivity of precedence gives the answer’s temporal conclusion about this particular approach. -/
theorem matthews_sequence_places_the_approach_of_the_tempter_after_the_fast_through_the_intermediate_hunger
    {T : Type}
    (endFast hunger approach : T)
    (earlier : T → T → Prop)
    (afterFasting : earlier endFast hunger)
    (thenApproach : earlier hunger approach)
    (transitiveOrder : ∀ a b c, earlier a b → earlier b c → earlier a c) :
    earlier endFast approach := transitiveOrder _ _ _ afterFasting thenApproach

/-- III.41.4, arg. 1. The objection compares bread supplied to a crowd and bread proposed for one’s own hunger. The favorable judgment is transferable only on a principle making the common outcome sufficient to fix the moral difference. -/
theorem the_feeding_miracle_excludes_a_disordered_motive_in_the_bread_proposal_only_if_moral_judgment_tracks_the_outward_effect_alone
    {A : Type}
    (crowd stones : A)
    (providesBread disordered : A → Prop)
    (crowdCase : providesBread crowd ∧ ¬ disordered crowd)
    (proposal : providesBread stones)
    (transfer : ∀ a b, providesBread a → providesBread b → (disordered a ↔ disordered b)) :
    ¬ disordered stones := fun d => crowdCase.2 ((transfer _ _ crowdCase.1 proposal).mpr d)

/-- III.41.4, ad 1. Aquinas contrasts the manna and the crowds lacking ordinary provision with the possibility of ordinary food in the proposed case. The need for nourishment is present in both. It alone cannot warrant an extraordinary provision under the stated rule. -/
theorem natural_hunger_and_a_missing_ordinary_supply_are_distinct_conditions_in_the_comparison_of_the_food_miracles
    {E : Type}
    (crowd proposed : E)
    (hungry ordinarySupply requiresExtraordinary : E → Prop)
    (crowdCase : hungry crowd ∧ ¬ ordinarySupply crowd)
    (personal : hungry proposed ∧ ordinarySupply proposed)
    (comparison : ∀ e, requiresExtraordinary e ↔ hungry e ∧ ¬ ordinarySupply e) :
    (requiresExtraordinary crowd ∧ ¬ requiresExtraordinary proposed) ∧ ¬ (∀ e, hungry e → requiresExtraordinary e) := by
  have ordinary : ¬ requiresExtraordinary proposed := fun h => ((comparison _).mp h).2 personal.2
  exact ⟨⟨(comparison _).mpr crowdCase,ordinary⟩,fun all => ordinary (all _ personal.1)⟩

/-- III.41.4, arg. 2. The objection reasons that a downward motion is the contrary of seeking to rise. To obtain a moral conclusion it must make external abasement exclude the intention of glory. -/
theorem a_lowering_of_the_body_conflicts_with_vainglory_only_when_bodily_and_intended_elevation_are_confused
    {A : Type}
    (temple : A)
    (lowersBody seeksGlory : A → Prop)
    (motion : lowersBody temple)
    (contrary : ∀ a, lowersBody a → ¬ seeksGlory a) :
    ¬ seeksGlory temple := contrary _ motion

/-- III.41.4, ad 2. The answer uses Augustine’s discussion of ostentation displayed even in shabby clothing. A deed that looks humble may be selected for public esteem. The combination defeats an inference from appearance to absence of vainglory. -/
theorem the_same_outward_abasement_can_serve_a_desire_to_be_admired
    {A : Type}
    (displayAct : A)
    (outwardlyLow seeksAdmiration : A → Prop)
    (augustine : outwardlyLow displayAct ∧ seeksAdmiration displayAct) :
    (∃ a, outwardlyLow a ∧ seeksAdmiration a) ∧ ¬ (∀ a, outwardlyLow a → ¬ seeksAdmiration a) := ⟨⟨displayAct,augustine⟩,fun all => all _ augustine.1 augustine.2⟩

/-- III.41.4, arg. 3. The objector sees acquisition and idolatry in the one proposed exchange and treats this plurality as inappropriate. Distinct objects defeat the rule of uniqueness for this offer, leaving open a relation between end and means. -/
theorem the_objection_from_two_sins_depends_on_giving_each_proposal_only_one_moral_object
    {A O : Type}
    (offer : A)
    (riches worship : O)
    (proposes : A → O → Prop)
    (pair : proposes offer riches ∧ proposes offer worship)
    (distinct : riches ≠ worship) :
    ¬ (∀ a x y, proposes a x → proposes a y → x = y) := fun one => distinct (one _ _ _ pair.1 pair.2)

/-- III.41.4, ad 3. Aquinas links worship as the demanded condition with dominion as the offered end. A willingness to do an unjust thing for the sake of that end supplies a criterion of inordinate desire, distinguishing the objects while explaining their conjunction. The offer is represented without imputing assent to Christ. -/
theorem an_unlawful_condition_for_obtaining_riches_can_disclose_the_disorder_in_the_desire_for_them
    {A O : Type}
    (offer : A)
    (dominion worship : O)
    (endOf meansOf : A → O → Prop)
    (illicit : O → Prop)
    (conditionalDisorder : A → Prop)
    (offerTerms : endOf offer dominion ∧ meansOf offer worship)
    (worshipDue : illicit worship)
    (criterion : ∀ a x y, endOf a x → meansOf a y → illicit y → conditionalDisorder a) :
    conditionalDisorder offer ∧ (∃ x, meansOf offer x ∧ illicit x) := ⟨criterion _ _ _ offerTerms.1 offerTerms.2 worshipDue,⟨worship,offerTerms.2,worshipDue⟩⟩

/-- III.41.4, arg. 4. The objection compares seven capital vices with three trials. Its counting argument depends on a separate restriction of one vice per trial. With that restriction and the stated counts exhaustive coverage is arithmetically impossible. -/
theorem seven_vices_would_require_seven_trials_only_if_one_trial_could_represent_at_most_one_vice
    (represented trials allVices : Nat)
    (three : trials = 3)
    (seven : allVices = 7)
    (oneEach : represented ≤ trials) :
    represented < allVices := by omega

/-- III.41.4, ad 4. Ambrose reads the three episodes as involving pleasure, glory and the desire for power. If every fault concerns a desire from one of these sources, representing all the sources suffices for coverage mediated by cause. -/
theorem representation_of_the_causes_of_desire_can_cover_every_fault_without_enumerating_one_trial_per_fault
    {V C : Type}
    (pleasure glory power : C)
    (root : V → C)
    (represented : C → Prop)
    (exhaustion : ∀ v, root v = pleasure ∨ root v = glory ∨ root v = power)
    (scenes : represented pleasure ∧ represented glory ∧ represented power) :
    ∀ v, represented (root v) := by
  intro v
  rcases exhaustion v with h | h | h
  · simpa only [h] using scenes.1
  · simpa only [h] using scenes.2.1
  · simpa only [h] using scenes.2.2

/-- III.41.4, arg. 5. The objection notes that Matthew and Luke reverse the last two trials and invokes the danger of vainglory even after victory. The formal conflict is conditional on interpreting both narrative orders as chronological claims about the same pair. -/
theorem inverting_two_episodes_contradicts_both_accounts_only_when_narrative_order_is_taken_as_strict_chronology_in_each
    {E : Type}
    (temple kingdoms : E)
    (beforeInTime : E → E → Prop)
    (matthewAsTime : beforeInTime temple kingdoms)
    (lukeAsTime : beforeInTime kingdoms temple)
    (asymmetry : ∀ a b, beforeInTime a b → ¬ beforeInTime b a) :
    False := asymmetry _ _ matthewAsTime lukeAsTime

/-- III.41.4, ad 5. Augustine distinguishes the common report that both events occurred from which came first. Aquinas adds that vainglory can lead to acquisitiveness and conversely. Two orderings agreeing on the occurrences show why those occurrences alone leave the sequence unsettled. -/
theorem the_evangelists_can_agree_on_both_occurrences_without_determining_a_unique_chronological_order
    {H : Type}
    (first second : H)
    (bothOccurred templeFirst : H → Prop)
    (one : bothOccurred first ∧ templeFirst first)
    (other : bothOccurred second ∧ ¬ templeFirst second) :
    ¬ (∀ h, bothOccurred h → templeFirst h) ∧ ¬ (∀ h, bothOccurred h → ¬ templeFirst h) := ⟨fun uniform => other.2 (uniform _ other.1),fun uniform => uniform _ one.1 one.2⟩

/-- III.41.4, arg. 6. The objection cites Jerome on overcoming in humility and treats a commanding dismissal as inconsistent with that end. The inference requires an unrestricted account of such speech. -/
theorem a_firm_rebuke_would_contradict_humility_if_every_such_rebuke_were_an_exercise_of_domination
    {A : Type}
    (reply : A)
    (humble imperious : A → Prop)
    (jerome : humble reply)
    (opposition : ∀ a, imperious a → ¬ humble a) :
    ¬ imperious reply := fun h => opposition _ h jerome

/-- III.41.4, ad 6. Aquinas interprets Christ’s responses by the object of the injury. He represents patience under personal insult and a spoken refusal where divine worship is demanded for another. The different responses fit the two objects. -/
theorem forbearance_of_personal_injury_and_rejection_of_an_appropriation_of_divine_honor_have_different_objects
    {E : Type}
    (insult idolatry : E)
    (personal divineHonor patient rebukes : E → Prop)
    (first : personal insult ∧ ¬ divineHonor insult)
    (second : divineHonor idolatry)
    (patience : ∀ e, personal e → patient e)
    (honor : ∀ e, divineHonor e → rebukes e) :
    (patient insult ∧ rebukes idolatry) ∧ insult ≠ idolatry := ⟨⟨patience _ first.1,honor _ second⟩,fun eq => first.2 (eq ▸ second)⟩

/-- III.41.4, arg. 7. The objection queries visibility both at the Temple and from the mountain. Its geographical challenge identifies the showing of the kingdoms with comprehensive direct sight. Under that interpretation a limit of sight defeats the proposed account. -/
theorem the_geographical_objection_depends_on_reading_showing_all_kingdoms_as_seeing_every_kingdom_immediately
    {E : Type}
    (mountain : E)
    (shown seesAll : E → Prop)
    (limit : ¬ seesAll mountain)
    (literalScope : ∀ e, shown e → seesAll e) :
    ¬ shown mountain := fun h => limit (literalScope _ h)

/-- III.41.4, ad 7. Aquinas reports a reading in which visible directions and a verbal account present kingdoms without their cities and peoples all being visible. Origen supplies a further moral reading about the reign of vices. The proof develops the relation between pointing and describing in the former reading. -/
theorem an_indicated_direction_and_a_spoken_description_can_present_a_kingdom_beyond_the_actual_view
    {K : Type}
    (distant : K)
    (indicated described visible presented : K → Prop)
    (reference : indicated distant ∧ described distant)
    (horizon : ¬ visible distant)
    (report : ∀ k, indicated k → described k → presented k) :
    (presented distant ∧ ¬ visible distant) ∧ ¬ (∀ k, presented k → visible k) := by
  have shows := report distant reference.1 reference.2
  exact ⟨⟨shows,horizon⟩,fun all => horizon (all distant shows)⟩

end Aquinas.TheFastAndTheOrderOfTheEvangelists
