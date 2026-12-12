import Scholasticism.Aquinas.TheFirstInstantThePriorIntervalAndTheRationalSoul

namespace Aquinas.TheSubjectOfConceptionAndTheModeOfItsCausation

/-- III.33.3, arg. 1. The objection reasons that what does not exist cannot be assumed. Inferring an interval before the union requires interpreting the condition of existence as strict temporal precedence. A simultaneous first existence and assumption counter the stronger formulation. -/
theorem the_need_for_something_to_exist_when_assumed_does_not_itself_require_that_it_exist_at_a_strictly_earlier_time
    {T : Type}
    (before : T → T → Prop)
    (priorExistence union : T)
    (same : priorExistence = union)
    (irreflexive : ∀ t, ¬ before t t) :
    ¬ before priorExistence union := fun step => irreflexive union (same ▸ step)

/-- III.33.3, ad 1. Aquinas distinguishes a process taking time from an instantaneous change. Lombard III.2 c.3 cites the same Fulgentian passage and distinguishes mediation by the rational soul from an earlier assumption of that soul. This removes an apparent interval between completing conception and taking the human body as one’s own. -/
theorem the_first_assumption_of_the_soul_and_of_the_flesh_can_be_simultaneous_with_the_completion_of_conception
    {T : Type}
    (conception soul flesh : T)
    (before : T → T → Prop)
    (animation : soul = conception)
    (bodily : flesh = conception)
    (order : ∀ t, ¬ before t t) :
    (soul = flesh ∧ ¬ before soul flesh) ∧ flesh = conception := ⟨Lombard.mediation_by_the_soul_does_not_put_its_assumption_at_an_earlier_time conception soul flesh before animation bodily order,bodily⟩

/-- III.33.3, arg. 2. The objection calls flesh already conceived at the terminus where it receives its soul. Calling the terminus a completion yields an earlier moment only if being complete at that boundary already requires a distinct interval before the boundary. -/
theorem completion_at_a_terminus_implies_a_further_delay_of_assumption_only_if_the_terminus_itself_is_excluded
    {T : Type}
    (terminus assumption : T)
    (before : T → T → Prop)
    (after : before terminus assumption)
    (strictness : ∀ t, ¬ before t t) :
    terminus ≠ assumption := by
  intro same
  subst assumption
  exact strictness terminus after

/-- III.33.3, ad 2. The reply is more than a reference back: Aquinas says the flesh in being conceived is at once conceived and animated. These descriptions at a single threshold do not yield a second, later threshold. -/
theorem the_same_instant_can_satisfy_being_conceived_being_complete_and_being_animated_without_a_gap
    {T : Type}
    (conceiving complete animated : T → Prop)
    (threshold : T)
    (first : conceiving threshold)
    (simultaneity : ∀ t, conceiving t → complete t ∧ animated t) :
    ∃ t, conceiving t ∧ complete t ∧ animated t := ⟨threshold,first,simultaneity _ first⟩

/-- III.33.3, arg. 3. The objection appeals to an Aristotelian order from imperfect to perfect in generation. Applying it to the personal union requires classifying that union as an acquired perfection of a preexisting subject. -/
theorem a_prior_imperfect_stage_in_every_generated_thing_would_give_a_stage_before_union_only_if_union_were_a_later_acquired_perfection
    {T : Type}
    (born notYetUnited : T → Prop)
    (start : T)
    (origin : born start)
    (development : ∀ t, born t → ∃ s, notYetUnited s) :
    ∃ s, notYetUnited s := development _ origin

/-- III.33.3, ad 3. Aquinas contrasts the Word assuming an imperfect human nature with a human individual already subsisting and advancing to union. At the first human instant personal assumption excludes the independent hypostasis that the second model requires. -/
theorem the_descent_of_the_word_excludes_the_model_of_an_independent_human_subject_rising_into_union
    {T : Type}
    (first : T)
    (assumed independent : T → Prop)
    (ascent : Prop)
    (descent : assumed first)
    (unity : ∀ t, assumed t → ¬ independent t)
    (photinus : ascent → independent first) :
    assumed first ∧ ¬ ascent := by
  have noOther := Aquinas.Tertia.the_assumed_humanity_does_not_begin_as_an_independent_preexisting_person T first assumed independent descent unity
  exact ⟨descent,fun model => noOther (photinus model)⟩

/-- III.33.3, s. c.. The text identified by the medieval citation as Augustine’s De fide ad Petrum is Fulgentius. Its denial of earlier separate flesh rules out any proposed stage described as both Christ’s conceived flesh and unassumed by the Word. -/
theorem the_rule_of_faith_excludes_any_first_stage_of_christs_conceived_flesh_apart_from_the_word
    {T : Type}
    (christsConceivedFlesh assumed : T → Prop)
    (ruleOfFaith : ∀ t, christsConceivedFlesh t → assumed t) :
    ¬ (∃ t, christsConceivedFlesh t ∧ ¬ assumed t) := by
  rintro ⟨t,flesh,apart⟩
  exact apart (ruleOfFaith _ flesh)

/-- III.33.4, arg. 1. Aquinas’s objector appeals to the truth of Christ’s human sonship. It identifies the nature of the one born with the causal mode by which that nature is received. The additional implication is what the reply tests. -/
theorem being_a_natural_son_gives_a_natural_mode_of_origin_only_if_the_nature_received_determines_the_manner_of_receiving_it
    {P : Type}
    (naturalSon naturallyConceived : P → Prop)
    (christ : P)
    (son : naturalSon christ)
    (transfer : ∀ p, naturalSon p → naturallyConceived p) :
    naturallyConceived christ := transfer _ son

/-- III.33.4, ad 1. Aquinas contrasts the exercise of an actual power of sight with the extraordinary way in which a blind person comes to possess it. The example defeats a universal transfer from natural operation to natural acquisition, as his Christological argument requires. -/
theorem the_healed_blind_person_can_see_by_a_natural_power_received_in_an_extraordinary_way
    {P : Type}
    (naturallySees miraculouslyRestored naturalAcquisition : P → Prop)
    (healed : P)
    (sight : naturallySees healed)
    (repair : miraculouslyRestored healed)
    (unusual : ∀ p, miraculouslyRestored p → ¬ naturalAcquisition p) :
    (naturallySees healed ∧ ¬ naturalAcquisition healed) ∧ ¬ (∀ p, naturallySees p → naturalAcquisition p) := by
  have gift := unusual _ repair
  exact ⟨⟨sight,gift⟩,fun all => gift (all _ sight)⟩

/-- III.33.4, arg. 2. The objection takes the ordinary proposition that Mary conceived to mean that the principal agency was a creature’s own power. The exclusion of a miracle depends on this construal of the attribution. -/
theorem attributing_conception_to_mary_would_exclude_a_miraculous_agent_only_if_her_attribution_were_principal_efficiency
    {E : Type}
    (attributedToMary creatureOnly miraculous : E → Prop)
    (event : E)
    (attribution : attributedToMary event)
    (agency : ∀ e, attributedToMary e → creatureOnly e)
    (limit : ∀ e, creatureOnly e → ¬ miraculous e) :
    ¬ miraculous event := limit _ (agency _ attribution)

/-- III.33.4, ad 2. The reply distinguishes an attribution grounded in maternal material and the location of the conception from an attribution of the immediate formative action. The previous question’s preparation theorem yields the distinction needed here. -/
theorem the_mothers_furnishing_of_matter_explains_why_conception_can_be_attributed_to_her_without_principal_efficient_agency
    {P : Type}
    (mother : P)
    (prepared directlyFormed furnished calledConceiving : P → Prop)
    (preparation : prepared mother)
    (maternalRole : ∀ p, prepared p → furnished p)
    (otherAgent : ¬ directlyFormed mother)
    (attribution : ∀ p, furnished p → calledConceiving p) :
    calledConceiving mother ∧ ¬ directlyFormed mother := by
  have source := Aquinas.Tertia.a_prior_act_of_preparation_is_distinct_from_immediate_efficient_formation P mother prepared directlyFormed furnished preparation maternalRole otherAgent
  exact ⟨attribution _ source.1,source.2⟩

/-- III.33.4, arg. 3. The objection takes a natural passive principle as sufficient for an unqualified classification of the whole change. With a natural maternal contribution that rule yields the proposed conclusion. -/
theorem calling_the_entire_change_natural_from_its_receptive_principle_requires_a_sufficiency_claim
    {E : Type}
    (naturalReception whollyNatural : E → Prop)
    (event : E)
    (reception : naturalReception event)
    (measure : ∀ e, naturalReception e → whollyNatural e) :
    whollyNatural event := measure _ reception

/-- III.33.4, ad 3. Aquinas explicitly restricts sufficiency to ordinary action by the corresponding natural agent. Holding a natural receptivity fixed while lacking the ordinary mode separates the broad claim from its qualified version. -/
theorem natural_receptivity_does_not_make_the_whole_change_natural_without_the_proper_agent_acting_in_the_usual_fashion
    {E : Type}
    (reception ordinaryMode whollyNatural : E → Prop)
    (event : E)
    (maternal : reception event)
    (divine : ¬ ordinaryMode event)
    (necessary : ∀ e, whollyNatural e → ordinaryMode e) :
    (reception event ∧ ¬ whollyNatural event) ∧ ¬ (∀ e, reception e → whollyNatural e) := by
  have exception : ¬ whollyNatural event := fun n => divine (necessary _ n)
  exact ⟨⟨maternal,exception⟩,fun all => exception (all _ maternal)⟩

/-- III.33.4, s. c.. Dionysius’s letter to Gaius describes Christ as doing what is human above the human manner and appeals to the Virgin conceiving supernaturally. A single example with both descriptions separates the underlying work from the manner of its performance. -/
theorem dionysiuss_formula_predicates_a_human_work_and_an_extraordinary_manner_of_one_action
    {E : Type}
    (humanWork surpassesOrdinary : E → Prop)
    (conception : E)
    (dionysius : humanWork conception ∧ surpassesOrdinary conception) :
    (∃ e, humanWork e ∧ surpassesOrdinary e) ∧ ¬ (∀ e, humanWork e → ¬ surpassesOrdinary e) := ⟨⟨conception,dionysius⟩,fun all => all _ dionysius.1 dionysius.2⟩

end Aquinas.TheSubjectOfConceptionAndTheModeOfItsCausation
