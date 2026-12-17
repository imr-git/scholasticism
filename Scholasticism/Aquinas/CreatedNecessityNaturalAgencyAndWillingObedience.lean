import Scholasticism.Aquinas.MoralEternalLaw
import Scholasticism.Aquinas.MoralWounds
import Scholasticism.Aquinas.SubjectionAndPrayer
import Scholasticism.Aquinas.OneOrderManyExemplarsAndTheKnowledgeOfEternalLaw

namespace Aquinas.CreatedNecessityNaturalAgencyAndWillingObedience

/-- I-II.93.4, arg. 1. The objector takes the justice of the divine will to make it rational and rationality to imply subordination. Existence of a subject that is eternal follows on those premises. -/
theorem calling_the_divine_will_rational_would_make_an_eternal_thing_subject_to_law_if_every_rational_reality_were_under_a_distinct_rule
    {K : Type}
    (volition : K)
    (eternal just rational ruled : K → Prop)
    (divine : eternal volition ∧ just volition)
    (justice : ∀ x, just x → rational x)
    (transfer : ∀ x, rational x → ruled x) :
    ∃ x, eternal x ∧ ruled x := ⟨volition,divine.1,transfer volition (justice volition divine.2)⟩

/-- I-II.93.4, ad 1. Aquinas explains rationality through the order of what is willed about creatures. The essential divine will is identical with divine reason. Governance of the effect therefore supplies no inference to governance over that will. -/
theorem the_will_identified_with_the_divine_essence_and_a_created_effect_of_that_will_stand_in_different_relations_to_law
    {K : Type}
    (will essence creature : K)
    (governed willedEffect : K → Prop)
    (identity : will = essence)
    (unruled : ¬ governed essence)
    (object : willedEffect creature)
    (wisdom : ∀ x, willedEffect x → governed x) :
    (governed creature ∧ ¬ governed will) ∧ creature ≠ will := by
  have g := wisdom creature object
  have n : ¬ governed will := fun h => unruled (identity ▸ h)
  exact ⟨⟨g,n⟩,fun e => n (e ▸ g)⟩

/-- I-II.93.4, arg. 2. The objection transfers what is said of the Son at the delivery of the kingdom to the eternal person without a natural qualification. It treats the king’s subjects as subjects of his law. -/
theorem the_sons_final_subjection_in_first_corinthians_yields_an_eternal_subject_under_law_if_the_subjection_is_predicated_without_qualification
    {P : Type}
    (son : P)
    (eternal subjectToFather underLaw : P → Prop)
    (sonship : eternal son)
    (paul : subjectToFather son)
    (royalOrder : ∀ p, subjectToFather p → underLaw p) :
    ∃ p, eternal p ∧ underLaw p := ⟨son,sonship,royalOrder son paul⟩

/-- I-II.93.4, ad 2. First Corinthians 15 concerns subjection according to the human nature. The Son is eternally begotten. The Third Part’s distinctions about qualified service support the denial of universal subjection, while the appropriation of the eternal law itself is reserved to a divine respect. -/
theorem the_subjection_predicated_of_the_son_in_his_humanity_does_not_put_his_uncreated_divinity_under_law
    {R : Type}
    (human divine : R)
    (applies subjectToLaw equalToFather appropriated : R → Prop)
    (humanity : subjectToLaw human)
    (deity : equalToFather divine)
    (equality : ∀ r, equalToFather r → ¬ subjectToLaw r)
    (actual : applies divine)
    (law : appropriated divine) :
    (subjectToLaw human ∧ ¬ (∀ r, applies r → subjectToLaw r)) ∧ appropriated divine ∧ ¬ subjectToLaw divine := by
  have qualified := Aquinas.SubjectionAndPrayer.qualifying_service_preserves_divine_equality human divine applies subjectToLaw equalToFather humanity deity equality actual
  exact ⟨qualified,law,equality divine deity⟩

/-- I-II.93.4, arg. 3. The third objection chooses a created necessary reality and places its persistence within providence. The affirmative example survives Aquinas’s distinction. -/
theorem the_permanence_of_an_incorporeal_created_substance_exhibits_a_necessary_thing_under_providence
    {K : Type}
    (incorporeal : K)
    (necessarilyPersists inProvidence subject : K → Prop)
    (witness : necessarilyPersists incorporeal ∧ inProvidence incorporeal)
    (law : ∀ x, inProvidence x → subject x) :
    ∃ x, necessarilyPersists x ∧ subject x := ⟨incorporeal,witness.1,law incorporeal witness.2⟩

/-- I-II.93.4, ad 3. Aquinas accepts the preceding argument on its stated domain. Applying his central result to a created necessary example and contrasting the uncreated essence identifies the failed unrestricted inference. -/
theorem accepting_the_created_necessary_example_leaves_the_status_of_the_uncreated_essence_open_to_a_different_judgment
    {K : Type}
    (effect essence : K)
    (necessary created governed underLaw : K → Prop)
    (nature : necessary effect ∧ created effect)
    (providence : ∀ x, created x → governed x)
    (ruleOfLaw : ∀ x, governed x → underLaw x)
    (divine : necessary essence ∧ ¬ underLaw essence) :
    (necessary effect ∧ underLaw effect) ∧ ¬ (∀ x, necessary x → underLaw x) := by
  have received :=  Aquinas.MoralEternalLaw.created_necessity_does_not_exempt_a_thing_from_eternal_law necessary created governed underLaw effect nature providence ruleOfLaw
  exact ⟨received,fun all => divine.2 (all essence divine.1)⟩

/-- I-II.93.4, s. c.. The counterauthority argues from the role of restraining someone who might do otherwise. Its generalization to every way a thing can be governed gives the negative conclusion. -/
theorem the_absence_of_alternatives_excludes_a_need_for_preventive_restraint_and_excludes_law_only_if_all_governance_serves_this_need
    {K : Type}
    (fixed : K)
    (canOtherwise needsRestraint underLaw : K → Prop)
    (necessary : ¬ canOtherwise fixed)
    (preventive : ∀ x, needsRestraint x → canOtherwise x)
    (identification : ∀ x, underLaw x → needsRestraint x) :
    ¬ underLaw fixed := fun h => necessary (preventive fixed (identification fixed h))

/-- I-II.93.4, ad 4. The fourth reply addresses the counterauthority. Aristotle’s distinction in Metaphysics V allows something necessary through another. Receiving the necessity by which alternatives are excluded connects invariance with the efficacy of the order. -/
theorem a_necessary_effect_can_owe_its_inability_to_be_otherwise_to_the_cause_from_which_it_receives_its_necessity
    {K : Type}
    (effect source : K)
    (receivesNecessity governedBy : K → K → Prop)
    (canOtherwise : K → Prop)
    (origin : receivesNecessity effect source)
    (necessity : ∀ x y, receivesNecessity x y → ¬ canOtherwise x)
    (dependence : ∀ x y, receivesNecessity x y → governedBy x y) :
    (¬ canOtherwise effect ∧ governedBy effect source) ∧ ¬ (∀ x, ¬ canOtherwise x → ¬ governedBy x source) := by
  have n := necessity effect source origin
  have g := dependence effect source origin
  exact ⟨⟨n,g⟩,fun all => all effect n g⟩

/-- I-II.93.5, arg. 1. The objection transposes the requirement of legal promulgation to every kind of subjection and restricts promulgation to understanders of notification. -/
theorem restricting_promulgation_to_announcement_would_exclude_a_nonrational_natural_subject_from_law
    {X : Type}
    (element : X)
    (subject notified understands : X → Prop)
    (silentNature : ¬ understands element)
    (reception : ∀ x, notified x → understands x)
    (universal : ∀ x, subject x → notified x) :
    ¬ subject element := fun h => silentNature (reception element (universal element h))

/-- I-II.93.5, ad 1. The reply states an analogy of effects. Promulgation impresses direction in a rational subject, while a natural agent receives an intrinsic active principle. The same directiveness therefore coexists with different modes of reception. -/
theorem notification_to_a_rational_agent_and_an_impressed_principle_in_a_natural_agent_can_each_supply_an_interior_source_of_direction
    {X : Type}
    (hearer element : X)
    (notified receivesPrinciple directed : X → Prop)
    (announcement : notified hearer)
    (nature : receivesPrinciple element)
    (humanRule : ∀ x, notified x → directed x)
    (naturalRule : ∀ x, receivesPrinciple x → directed x)
    (noWords : ¬ notified element) :
    (directed hearer ∧ directed element) ∧ ¬ (∀ x, directed x → notified x) := by
  have e := naturalRule element nature
  exact ⟨⟨humanRule hearer announcement,e⟩,fun all => noWords (all element e)⟩

/-- I-II.93.5, arg. 2. The objection gives the ethical sense of taking part in reason the same scope as being moved by divine reason. -/
theorem irrationality_excludes_governance_by_supreme_reason_if_obedience_to_reason_always_requires_a_rational_faculty
    {X : Type}
    (element : X)
    (rational obeysReason underLaw : X → Prop)
    (irrational : ¬ rational element)
    (sharing : ∀ x, obeysReason x → rational x)
    (obedience : ∀ x, underLaw x → obeysReason x) :
    ¬ underLaw element := fun h => irrational (sharing element (obedience element h))

/-- I-II.93.5, ad 2. The analogy takes a bodily member moved by a person’s command. It does not require the member to apprehend the command. An earlier result about the activity of an irrational natural subject supplies the parallel case under divine reason. -/
theorem a_bodily_member_moved_by_reason_exemplifies_direction_without_a_separate_rational_apprehension_in_what_is_moved
    {X : Type}
    (limb element : X)
    (impressed moved apprehends : X → Prop)
    (member : moved limb ∧ ¬ apprehends limb)
    (nature : impressed element)
    (direction : ∀ x, impressed x → moved x)
    (irrational : ¬ apprehends element) :
    (moved limb ∧ ¬ apprehends limb) ∧ (moved element ∧ ¬ apprehends element) ∧ ¬ (∀ x, moved x → apprehends x) := by
  have natural := Aquinas.MoralEternalLaw.natural_inclination_orders_an_irrational_creature_without_recognition impressed moved apprehends element nature direction irrational
  exact ⟨member,natural,fun all => irrational (all element natural.1)⟩

/-- I-II.93.5, arg. 3. The objection appeals to a real defect and assumes that perfect efficacy excludes such a defect in every subordinate operation. -/
theorem a_particular_natural_failure_challenges_divine_governance_only_if_perfect_efficacy_excludes_every_particular_failure
    {E : Type}
    (failure : E)
    (defective underEfficaciousLaw : E → Prop)
    (event : defective failure)
    (noDefects : ∀ e, underEfficaciousLaw e → ¬ defective e) :
    ¬ underEfficaciousLaw failure := fun h => noDefects failure h event

/-- I-II.93.5, ad 3. Aquinas places failures at the level of a particular agent. They presuppose an event whose existence falls within universal providence, and hence within eternal law. The argument distinguishes the two orders without denying the defect. -/
theorem failure_outside_the_order_of_a_particular_cause_can_still_fall_within_the_order_of_universal_providence
    {E : Type}
    (event : E)
    (actual intendedByParticular inProvidence underLaw : E → Prop)
    (occurrence : actual event)
    (failure : ¬ intendedByParticular event)
    (universality : ∀ e, actual e → inProvidence e)
    (governance : ∀ e, inProvidence e → underLaw e) :
    (underLaw event ∧ ¬ intendedByParticular event) ∧ ¬ (∀ e, underLaw e → intendedByParticular e) := by
  have h := governance event (universality event occurrence)
  exact ⟨⟨h,failure⟩,fun all => failure (all event h)⟩

/-- I-II.93.5, s. c.. Aquinas invokes Wisdom’s description of bounds appointed for the sea. It supplies the affirmative example needed against the proposed restriction to rational subjects. -/
theorem the_boundary_given_to_the_waters_in_proverbs_exemplifies_order_in_a_subject_without_rational_apprehension
    {X : Type}
    (waters : X)
    (bounded rational followsOrder : X → Prop)
    (proverbs : bounded waters)
    (nature : ¬ rational waters)
    (meaning : ∀ x, bounded x → followsOrder x) :
    (∃ x, followsOrder x ∧ ¬ rational x) ∧ ¬ (∀ x, followsOrder x → rational x) := by
  have h := meaning waters proverbs
  exact ⟨⟨waters,h,nature⟩,fun all => nature (all waters h)⟩

/-- I-II.93.6, arg. 1. The objector applies Galatians 5 to the Spirit-led persons of Romans 8 as a counterexample to universal subjection. -/
theorem combining_adoptive_sonship_in_romans_with_galatians_excludes_every_subject_only_if_under_law_is_read_in_one_unqualified_sense
    {P : Type}
    (child : P)
    (adopted led underLaw : P → Prop)
    (adoption : adopted child)
    (romans : ∀ p, adopted p → led p)
    (galatians : ∀ p, led p → ¬ underLaw p) :
    ∃ p, adopted p ∧ ¬ underLaw p := ⟨child,adoption,galatians child (romans child adoption)⟩

/-- I-II.93.6, ad 1. The first reading denies the servile mode of abstention in someone acting through infused charity. The second concerns an act attributed principally to the Spirit. The qualification by authorship is kept separate from the person’s fulfillment of the law. -/
theorem fulfilling_the_law_by_charity_and_acting_through_the_spirit_answer_two_distinct_readings_of_not_being_under_law
    {P A : Type}
    (person : P)
    (act : A)
    (led loves fulfills servesByFear : P → Prop)
    (fromSpirit : A → Prop)
    (subjectAsSpiritsAct : A → Prop)
    (guidance : led person)
    (charity : ∀ p, led p → loves p)
    (obedience : ∀ p, loves p → fulfills p ∧ ¬ servesByFear p)
    (attribution : fromSpirit act)
    (freedom : ∀ a, fromSpirit a → ¬ subjectAsSpiritsAct a) :
    (fulfills person ∧ ¬ servesByFear person) ∧ ¬ subjectAsSpiritsAct act ∧ ¬ (∀ p, fulfills p → servesByFear p) := by
  have h := obedience person (charity person guidance)
  exact ⟨h,freedom act attribution,fun all => h.2 (all person h.1)⟩

/-- I-II.93.6, arg. 2. The objection reads resistance of an agent’s carnal act as excluding all subjection of that person. -/
theorem the_fleshly_mind_described_as_unsubject_in_romans_yields_a_counterexample_given_a_person_dominated_by_it
    {P : Type}
    (person : P)
    (dominated resists subject : P → Prop)
    (humanCase : dominated person)
    (romans : ∀ p, dominated p → resists p)
    (exclusion : ∀ p, resists p → ¬ subject p) :
    ¬ (∀ p, subject p) := fun all => exclusion person (romans person humanCase) (all person)

/-- I-II.93.6, ad 2. Aquinas refers to the earlier account of the remaining good of nature. His distinction of action and passion supplies a second basis of subjection. Both deductions are needed to obtain the conjunction for one and the same person. -/
theorem resistance_to_law_in_action_can_leave_both_the_natural_root_of_virtue_and_subjection_by_consequence_intact
    {P : Type}
    (person : P)
    (rational hasRoot impeded disobeys undergoes subject : P → Prop)
    (nature : rational person)
    (obstacle : impeded person)
    (foundation : ∀ p, rational p → hasRoot p)
    (act : disobeys person)
    (consequence : ∀ p, disobeys p → undergoes p)
    (orderOfJustice : ∀ p, undergoes p → subject p) :
    (impeded person ∧ hasRoot person) ∧ (disobeys person ∧ subject person) := by
  have root := Aquinas.MoralWounds.impediments_leave_the_natural_root_of_virtue rational hasRoot impeded person nature obstacle foundation
  have passive := Aquinas.MoralEternalLaw.failure_of_obedience_leaves_subjection_by_consequence disobeys undergoes subject person act consequence orderOfJustice
  exact ⟨root,act,passive⟩

/-- I-II.93.6, arg. 3. Augustine describes the law through meriting beatitude or misery. The objection treats that operation as exhaustive of what the law does for a person already at the end. -/
theorem the_end_of_meriting_excludes_continued_governance_only_if_subjection_always_requires_present_acquisition_of_the_end
    {P : Type}
    (arrived : P)
    (merits subject : P → Prop)
    (finished : ¬ merits arrived)
    (exclusive : ∀ p, subject p → merits p) :
    ¬ subject arrived := fun h => finished (exclusive arrived h)

/-- I-II.93.6, ad 3. Aquinas’s analogy of weight makes one principle account for the path toward a place and rest there. The theological application distinguishes reaching the end in a state of merit from continuance under the same order after merit has ceased. -/
theorem one_cause_can_govern_both_motion_to_an_end_and_remaining_there_after_motion_has_ceased
    {S K : Type}
    (journey rest : S)
    (law : K)
    (governedBy : S → K → Prop)
    (movesToward remains merits : S → Prop)
    (way : movesToward journey)
    (arrival : remains rest)
    (motion : ∀ s, movesToward s → governedBy s law)
    (conservation : ∀ s, remains s → governedBy s law)
    (finality : ¬ merits rest) :
    (governedBy journey law ∧ governedBy rest law) ∧ ¬ (∀ s, governedBy s law → merits s) := by
  have h := conservation rest arrival
  exact ⟨⟨motion journey way,h⟩,fun all => finality (all rest h)⟩

/-- I-II.93.6, s. c.. The City of God describes the universal order of the Creator. Applying its scope to a person in discord makes the difference between governance and the agent’s own peaceful conduct explicit. -/
theorem augustines_peace_of_the_universe_encompasses_even_the_subject_whose_own_conduct_is_disordered
    {P : Type}
    (dissenter : P)
    (created governed personallyPeaceful : P → Prop)
    (person : created dissenter)
    (discord : ¬ personallyPeaceful dissenter)
    (universalPeace : ∀ p, created p → governed p) :
    (governed dissenter ∧ ¬ personallyPeaceful dissenter) ∧ ¬ (∀ p, governed p → personallyPeaceful p) := by
  have h := universalPeace dissenter person
  exact ⟨⟨h,discord⟩,fun all => discord (all dissenter h)⟩

end Aquinas.CreatedNecessityNaturalAgencyAndWillingObedience
