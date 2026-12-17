import Scholasticism.Aquinas.IndividualsAndUnboundedObjectsOfKnowledge

namespace Aquinas.Prima

/-- ST I. 14.13, arg. 1 Must a necessary cause have only necessary effects?. -/
theorem the_first_objection_requires_necessity_to_pass_from_the_first_cause_to_every_effect
    (Kind : Type)
    (first event : Kind)
    (necessary contingent : Kind → Prop)
    (causes : Kind → Kind → Prop)
    (source : necessary first ∧ causes first event)
    (inheritance : ∀ x y, necessary x → causes x y → necessary y)
    (exclusion : ∀ x, necessary x → ¬ contingent x)
    : ¬ contingent event := exclusion _ (inheritance _ _ source.1 source.2)

/-- ST I. 14.13, arg. 2 The necessary conditional with a necessary antecedent. -/
theorem modal_closure_is_valid_when_the_known_antecedent_and_the_consequent_keep_one_scope
    (Kind : Type)
    (eligible foreknown occurs : Kind → Prop)
    (fixedAntecedent : ∀ w, eligible w → foreknown w)
    (factivity : ∀ w, eligible w → foreknown w → occurs w)
    : ∀ w, eligible w → occurs w := fun w h => factivity _ h (fixedAntecedent _ h)

/-- ST I. 14.13, arg. 3 Certainty of knowledge and necessity of its object. -/
theorem a_requirement_of_absolute_necessity_for_every_known_object_excludes_contingents_by_definition
    (Kind : Type)
    (event : Kind)
    (divinelyKnown necessaryInItself futureContingent : Kind → Prop)
    (transfer : ∀ x, divinelyKnown x → necessaryInItself x)
    (contingency : ∀ x, futureContingent x → ¬ necessaryInItself x)
    (candidate : futureContingent event)
    : ¬ divinelyKnown event := fun h => contingency _ candidate (transfer _ h)

/-- ST I. 14.13, s. c. All human deeds and an act of free choice. -/
theorem the_psalms_universal_scope_reaches_a_freely_chosen_human_deed
    (Kind : Type)
    (chosenDeed : Kind)
    (humanDeed contingent known : Kind → Prop)
    (human : humanDeed chosenDeed ∧ contingent chosenDeed)
    (psalm : ∀ x, humanDeed x → known x)
    : ∃ x, humanDeed x ∧ contingent x ∧ known x := ⟨chosenDeed,human.1,human.2,psalm _ human.1⟩

/-- ST I. 14.13, co. Socrates sitting. -/
theorem socrates_can_be_known_as_seated_in_the_present_while_his_sitting_has_a_contingent_cause
    (Person Kind : Type)
    (sitting : Person)
    (moment : Kind)
    (actualAt eternallyPresent knownAsPresent : Person → Kind → Prop)
    (contingentInCause : Person → Prop)
    (eternity : ∀ x t, actualAt x t → eternallyPresent x t)
    (sight : ∀ x t, eternallyPresent x t → knownAsPresent x t)
    (actual : actualAt sitting moment)
    (cause : contingentInCause sitting)
    : actualAt sitting moment ∧ contingentInCause sitting ∧ knownAsPresent sitting moment := ⟨actual,future_contingent_known_in_its_presence Person Kind actualAt eternallyPresent knownAsPresent contingentInCause eternity sight sitting moment cause actual⟩

/-- ST I. 14.13, co. The limit of knowing a contingent in its cause alone. -/
theorem indistinguishable_causal_antecedents_with_different_outcomes_cannot_determine_one_prediction
    (Person Kind : Type)
    (sitting standing : Person)
    (dataAt : Person → Kind)
    (seated : Person → Prop)
    (predict : Kind → Prop)
    (sameData : dataAt sitting = dataAt standing)
    (outcomes : seated sitting ∧ ¬ seated standing)
    : ¬ (∀ w, predict (dataAt w) ↔ seated w) := fun rule => outcomes.2 ((rule standing).1 (sameData ▸ (rule sitting).2 outcomes.1))

/-- ST I. 14.13, ad 1 Sun and germinating plant. -/
theorem unfailing_sunlight_does_not_make_a_seed_germinate_in_every_proximate_condition
    (Kind : Type)
    (favorable unsuitable : Kind)
    (sun localReady germinates : Kind → Prop)
    (remote : ∀ w, sun w)
    (variation : localReady favorable ∧ ¬ localReady unsuitable)
    (proximate : ∀ w, germinates w ↔ sun w ∧ localReady w)
    : germinates favorable ∧ ¬ germinates unsuitable ∧ ¬ (∀ w, sun w → germinates w) := by
  have noGrowth : ¬ germinates unsuitable := fun h => variation.2 ((proximate _).1 h).2
  exact ⟨(proximate _).2 ⟨remote _,variation.1⟩,noGrowth,fun h => noGrowth (h _ (remote _))⟩

/-- ST I. 14.13, ad 2 A past reference to the future. -/
theorem a_past_orientation_to_a_future_event_may_be_fixed_even_if_the_event_fails
    (Kind : Type)
    (beforeEvent afterEvent : Kind)
    (hadAnticipated nowOccurs : Kind → Prop)
    (fixedPast : ∀ w, hadAnticipated w)
    (nonfulfillment : ¬ nowOccurs afterEvent)
    : hadAnticipated beforeEvent ∧ hadAnticipated afterEvent ∧ ¬ nowOccurs afterEvent := ⟨fixedPast _,fixedPast _,nonfulfillment⟩

/-- ST I. 14.13, ad 2 The content of an utterance. -/
theorem a_true_report_can_embed_a_false_assertion_without_inheriting_its_truth_value
    (Kind : Type)
    (falseClaim : Kind)
    (uttered trueContent trueReport : Kind → Prop)
    (utterance : uttered falseClaim ∧ ¬ trueContent falseClaim)
    (reporting : ∀ p, trueReport p ↔ uttered p)
    : trueReport falseClaim ∧ ¬ (∀ p, trueReport p → trueContent p) := ⟨(reporting _).2 utterance.1,fun h => utterance.2 (h _ ((reporting _).2 utterance.1))⟩

/-- ST I. 14.13, ad 2 Why appeal to the proximate cause does not repair any conditional. -/
theorem the_unfailing_remote_cause_alone_cannot_supply_the_conditional_about_the_plant
    (Kind : Type)
    (favorable unsuitable : Kind)
    (sun localReady germinates : Kind → Prop)
    (remote : ∀ w, sun w)
    (variation : localReady favorable ∧ ¬ localReady unsuitable)
    (proximate : ∀ w, germinates w ↔ sun w ∧ localReady w)
    : ¬ (∀ w, sun w → germinates w) := (unfailing_sunlight_does_not_make_a_seed_germinate_in_every_proximate_condition Kind favorable unsuitable sun localReady germinates remote variation proximate).2.2

/-- ST I. 14.13, ad 2 The scope of the consequent in Aquinas’s own answer. -/
theorem necessity_under_the_present_divine_view_and_necessity_over_proximate_alternatives_have_distinct_domains
    (Kind : Type)
    (actual other : Kind)
    (preservingPresent proximalAlternative occurs : Kind → Prop)
    (present : preservingPresent actual)
    (truth : ∀ w, preservingPresent w → occurs w)
    (alternate : proximalAlternative other ∧ ¬ occurs other)
    : occurs actual ∧ (∀ w, preservingPresent w → occurs w) ∧ ¬ (∀ w, proximalAlternative w → occurs w) := ⟨truth _ present,truth,fun h => alternate.2 (h _ alternate.1)⟩

/-- ST I. 14.13, ad 3 The traveler and the observer above the road. -/
theorem the_travelers_view_can_omit_a_later_walker_while_the_elevated_view_includes_both
    (Kind : Type)
    (first follower : Kind)
    (onRoad seenFromAbove seenByTraveler : Kind → Prop)
    (travelers : onRoad first ∧ onRoad follower)
    (wholeRoad : ∀ x, onRoad x → seenFromAbove x)
    (limited : ¬ seenByTraveler follower)
    : (seenFromAbove first ∧ seenFromAbove follower) ∧ ¬ (∀ x, seenFromAbove x → seenByTraveler x) := ⟨⟨wholeRoad _ travelers.1,wholeRoad _ travelers.2⟩,fun h => limited (h _ (wholeRoad _ travelers.2))⟩

/-- ST I. 14.13, ad 3 The composed assertion and the thing considered apart. -/
theorem the_necessity_of_factivity_does_not_make_an_act_necessary_in_all_its_own_causal_alternatives
    (Kind : Type)
    (actual : Kind)
    (known occurs : Kind → Prop)
    (factivity : ∀ w, known w → occurs w)
    (caseKnown : known actual)
    (alternatives : ∃ w, ¬ occurs w)
    : occurs actual ∧ (∃ w, ¬ occurs w ∧ ¬ known w) ∧ ¬ (∀ w, occurs w) := by
  obtain ⟨h,other⟩ := Lombard.foreknowledge_is_infallible_in_each_circumstance actual known occurs factivity caseKnown alternatives
  exact ⟨h,other,fun all => by obtain ⟨w,no⟩ := alternatives; exact no (all w)⟩

/-- ST I. 14.13, ad 3 The objection from inseparable predicates. -/
theorem a_temporally_unvarying_knowledge_relation_need_not_be_an_intrinsic_quality_of_the_object
    (Kind : Type)
    (stone : Kind)
    (continuouslyKnown materialInItself materiallyInIntellect : Kind → Prop)
    (stoneCase : continuouslyKnown stone ∧ materialInItself stone ∧ ¬ materiallyInIntellect stone)
    : ¬ (∀ x, continuouslyKnown x → materialInItself x → materiallyInIntellect x) := fun h => stoneCase.2.2 (h _ stoneCase.1 stoneCase.2.1)

end Aquinas.Prima
