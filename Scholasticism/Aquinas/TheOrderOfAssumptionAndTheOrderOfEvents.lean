import Scholasticism.Aquinas.OrderOfAssumption

namespace Aquinas.TheOrderOfAssumptionAndTheOrderOfEvents

/-- III.6.1, s. c.. In the letter to Volusianus the rational soul is taken and the body through the soul. Extending the relation to the whole person requires the soul and body together to constitute this human whole. -/
theorem augustines_whole_man_includes_the_rational_principle_through_which_the_body_belongs_to_the_assumed_humanity
    {K : Type}
    (soul body : K)
    (taken : K → Prop)
    (through : K → K → Prop)
    (wholeTaken : Prop)
    (rational : taken soul)
    (mediation : through body soul)
    (extendsToBody : ∀ x y, through x y → taken y → taken x)
    (integrity : taken soul → taken body → wholeTaken) :
    (taken soul ∧ taken body) ∧ wholeTaken := by
  have h := extendsToBody _ _ mediation rational
  exact ⟨⟨rational,h⟩,integrity rational h⟩

/-- III.6.3, arg. 1. The objection applies a rule about reaching the middle before the end to the prior article’s account of the soul’s mediating role. -/
theorem taking_the_soul_as_a_middle_term_implies_earlier_assumption_only_if_the_order_of_mediation_is_temporal
    {K : Type}
    (soul flesh : K)
    (mediates earlier : K → K → Prop)
    (throughSoul : mediates soul flesh)
    (passageInTime : ∀ x y, mediates x y → earlier x y) :
    earlier soul flesh := passageInTime _ _ throughSoul

/-- III.6.3, s. c.. John Damascene rejects a union of the mind with the Word predating the incarnation and the name Christ based on that purported union. Names actually used in prophecy are outside this exclusion. -/
theorem the_name_christ_cannot_derive_from_a_hypothetical_prior_union_of_the_mind_if_that_union_begins_in_the_incarnation
    {T : Type}
    (priorToIncarnation mindUnited namedForUnion : T → Prop)
    (damascene : ∀ t, priorToIncarnation t → ¬ mindUnited t)
    (basis : ∀ t, namedForUnion t → mindUnited t) :
    ¬ (∃ t, priorToIncarnation t ∧ namedForUnion t) := fun ⟨t,h,n⟩ => damascene t h (basis t n)

/-- III.6.3, ad 1. If soul and flesh are assumed at one moment, the strict temporal order is irreflexive there. This gives a specific failure of the claim that every mediator is prior in time. -/
theorem a_soul_can_mediate_in_nature_while_sharing_the_fleshs_time_of_assumption
    {K T : Type}
    (soul flesh : K)
    (atTime : K → T)
    (before : T → T → Prop)
    (mediates : K → K → Prop)
    (naturalOrder : mediates soul flesh)
    (sameTime : atTime soul = atTime flesh)
    (strict : ∀ t, ¬ before t t) :
    mediates soul flesh ∧ ¬ (∀ x y, mediates x y → before (atTime x) (atTime y)) := ⟨naturalOrder,fun all => strict _ (sameTime ▸ all _ _ naturalOrder)⟩

/-- III.6.4, s. c.. Damascene uses simultaneity twice. Taking Word’s flesh and living, rational flesh from the same first moment excludes an intervening stage of flesh assumed without its soul. -/
theorem the_same_first_instant_for_flesh_of_the_word_and_rationally_animated_flesh_excludes_either_priority
    {T : Type}
    (wordFlesh animated incarnation : T)
    (earlier : T → T → Prop)
    (word : wordFlesh = incarnation)
    (soul : animated = incarnation)
    (order : ∀ t, ¬ earlier t t) :
    wordFlesh = animated ∧ ¬ earlier wordFlesh animated ∧ ¬ earlier animated wordFlesh := by
  subst wordFlesh
  subst animated
  exact ⟨rfl,order _,order _⟩

/-- III.6.5, arg. 3. The objection takes the union from which the composite results as the end reached by assumption. Identifying those relata transfers the priority of the parts to that end. -/
theorem priority_of_parts_to_their_composite_reaches_the_end_of_assumption_only_if_the_two_unions_are_identified
    {U : Type}
    (naturalUnion personalEnd : U)
    (partsPresupposed : U → Prop)
    (composition : partsPresupposed naturalUnion)
    (identifies : naturalUnion = personalEnd) :
    partsPresupposed personalEnd := identifies ▸ composition

/-- III.6.5, s. c.. Damascene distinguishes what enters the personal composition immediately from constituents of a constituent. Both soul and body reach the assumed whole by that latter relation. -/
theorem humanity_can_be_an_immediate_term_of_the_personal_union_while_soul_and_body_are_constituents_of_that_term
    {K : Type}
    (soul flesh humanity deity : K)
    (immediate : K → Prop)
    (constituent reachesThrough : K → K → Prop)
    (terms : immediate humanity ∧ immediate deity)
    (humanParts : constituent soul humanity ∧ constituent flesh humanity)
    (mediated : ∀ p w, constituent p w → immediate w → reachesThrough p w) :
    immediate deity ∧ reachesThrough soul humanity ∧ reachesThrough flesh humanity := ⟨terms.2,mediated _ _ humanParts.1 terms.1,mediated _ _ humanParts.2 terms.1⟩

/-- III.6.5, ad 3. The term of assumption is personal union. What is constituted by soul and body is a human nature. Aquinas objects to identifying the two explananda. -/
theorem distinguishing_the_union_of_parts_from_the_end_of_assumption_blocks_the_transfer_of_the_parts_priority
    {U : Type}
    (partsUnion personalEnd : U)
    (constitutesNature personal : U → Prop)
    (physical : constitutesNature partsUnion)
    (hypostatic : personal personalEnd)
    (respects : ∀ u, constitutesNature u → ¬ personal u) :
    partsUnion ≠ personalEnd ∧ ¬ (∀ u, constitutesNature u → personal u) := ⟨fun e => respects _ physical (e ▸ hypostatic),fun all => respects _ physical (all _ physical)⟩

/-- III.6.6, s. c.. Habitual grace qualifies a soul. To make it the formal means of the union would classify the union itself as accidental. III.2 has already assigned the union to subsistence. -/
theorem an_accidental_perfection_of_the_soul_cannot_formally_constitute_a_union_in_personal_subsistence
    {G U : Type}
    (grace : G)
    (union : U)
    (accidentalGift : G → Prop)
    (accidentalUnion personal : U → Prop)
    (formalMeans : G → U → Prop)
    (habit : accidentalGift grace)
    (hypostatic : personal union)
    (distinction : ∀ u, personal u → ¬ accidentalUnion u)
    (kind : ∀ g u, accidentalGift g → formalMeans g u → accidentalUnion u) :
    ¬ formalMeans grace union := fun h => distinction _ hypostatic (kind _ _ habit h)

end Aquinas.TheOrderOfAssumptionAndTheOrderOfEvents
