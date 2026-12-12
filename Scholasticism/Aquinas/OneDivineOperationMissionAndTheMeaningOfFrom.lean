import Scholasticism.Aquinas.TheAncestralConditionAndTheTitheOfLevi

namespace Aquinas.OneDivineOperationMissionAndTheMeaningOfFrom

/-- III.32.1, arg. 1. Augustine teaches the undivided external works of the Trinity. The objection takes a special attribution to one person to require the others to be excluded. The consequence follows on that additional interpretation. -/
theorem the_common_operation_would_preclude_the_special_attribution_only_if_attribution_always_meant_exclusive_agency
    {P : Type}
    (works named : P → Prop)
    (father spirit : P)
    (common : works father ∧ works spirit)
    (exclusive : named spirit → ¬ works father) :
    ¬ named spirit := fun n => exclusive n common.1

/-- III.32.1, ad 1. Aquinas attributes authority respecting the Son to the Father, actual assumption to the Son, and formation of the body to the Spirit. Lombard III.4 c.1 establishes the compatibility of the Spirit’s naming and the Father’s actual agency. Here an attribution respecting the Son is added without dividing the common operation. -/
theorem naming_the_formation_to_the_spirit_and_the_assumption_to_the_son_preserves_the_fathers_agency
    {P : Type}
    (father son spirit : P)
    (effects : P → P → Prop)
    (namesFormation assumesFlesh : P → Prop)
    (common : ∀ p, effects p son)
    (recipient : ∀ p q, effects p q → q = son)
    (persons : father ≠ son)
    (named : namesFormation spirit)
    (other : ¬ namesFormation father)
    (personal : assumesFlesh son) :
    (namesFormation spirit ∧ effects spirit son) ∧ (effects father son ∧ assumesFlesh son) := by
  have prior := Lombard.attribution_to_the_spirit_is_compatible_with_the_fathers_agency_in_the_same_union father son spirit effects namesFormation common recipient persons named other
  exact ⟨prior.1,prior.2.1,personal⟩

/-- III.32.1, arg. 2. Galatians 4 joins the Son sent and born of a woman. The objection takes the event’s identity as warrant for transferring the Father’s distinctive attribution under the first description to the second. This requires invariance under a change of descriptive respect. -/
theorem identifying_the_event_of_sending_and_conception_transfers_a_special_attribution_only_if_the_description_does_not_change_it
    {R : Type}
    (sameEvent : R → R → Prop)
    (fathers : R → Prop)
    (sending birth : R)
    (one : sameEvent sending birth)
    (mission : fathers sending)
    (invariant : ∀ a b, sameEvent a b → fathers a → fathers b) :
    fathers birth := invariant _ _ one mission

/-- III.32.1, ad 2. Sending is considered with respect to the person sent; conception concerns the body formed; assumption belongs to the Son. Assigning mission and formation to different persons therefore distinguishes descriptive respects even when the event itself is one. -/
theorem the_same_event_can_be_referred_to_different_persons_as_mission_assumption_and_formation
    {R P : Type}
    (focus : R → P)
    (sending forming : R)
    (father spirit : P)
    (mission : focus sending = father)
    (body : focus forming = spirit)
    (persons : father ≠ spirit) :
    focus sending ≠ focus forming ∧ sending ≠ forming := by
  have objects : focus sending ≠ focus forming := fun same => persons (mission.symm.trans (same.trans body))
  exact ⟨objects,fun same => objects (congrArg focus same)⟩

/-- III.32.1, arg. 3. The objection identifies Wisdom with Christ and Wisdom’s house in Proverbs 9 with his body. Building by the Son follows on that interpretation; an exclusion of the Spirit needs an extra premise about divine activity. -/
theorem wisdoms_building_her_house_would_exclude_the_spirit_only_if_building_by_the_son_were_exclusive
    {P : Type}
    (builds : P → Prop)
    (son spirit : P)
    (proverbs : builds son)
    (exclusive : ∀ p, builds p → p = son)
    (distinct : spirit ≠ son) :
    builds son ∧ ¬ builds spirit := ⟨proverbs,fun h => distinct (exclusive _ h)⟩

/-- III.32.1, ad 3. The Questions attributed here to Augustine are Ambrosiaster’s q.52. House can be interpreted as the Church or the body. In the bodily reading, unity of divine nature and will allows the work of the Spirit to be attributed also to the Son. The ambiguity of house does not require exclusive builders. -/
theorem the_two_readings_of_wisdoms_house_are_compatible_with_attributing_the_work_of_the_spirit_to_the_son
    {H : Type}
    (sonBuilds spiritBuilds calledHouse : H → Prop)
    (church body : H)
    (churchReading : calledHouse church ∧ sonBuilds church)
    (bodilyReading : calledHouse body ∧ spiritBuilds body)
    (shared : ∀ h, spiritBuilds h → sonBuilds h) :
    (calledHouse church ∧ sonBuilds church) ∧ (calledHouse body ∧ sonBuilds body ∧ spiritBuilds body) := ⟨churchReading,bodilyReading.1,shared _ bodilyReading.2,bodilyReading.2⟩

/-- III.32.1, s. c.. In Luke 1 the angel explicitly names the Holy Spirit as coming upon Mary. This gives a named agent in the announcement while its relation to the other divine persons remains to be explained. -/
theorem lukes_naming_of_the_spirit_supplies_the_person_to_whom_the_work_is_attributed
    {P : Type}
    (namedInMessage : P → Prop)
    (spirit : P)
    (luke : namedInMessage spirit) :
    ∃ p, namedInMessage p := ⟨spirit,luke⟩

/-- III.32.1, co.. Aquinas and Lombard III.4 c.2 both cite Augustine Enchiridion 40 in interpreting the work of the Holy Spirit. From the beginning of assumed human existence there is personal union. This excludes an earlier human act acquiring the union and grounds the reference to grace within the article’s second consideration. -/
theorem grace_at_the_first_instant_of_personal_union_excludes_merit_accrued_before_the_union
    {T : Type}
    (alive united earns : T → Prop)
    (beginning : T)
    (fromFirst : ∀ t, alive t → united t)
    (antecedent : ∀ t, earns t → alive t ∧ ¬ united t)
    (onset : alive beginning) :
    united beginning ∧ ¬ (∃ t, earns t) := ⟨fromFirst _ onset,Lombard.the_presence_of_union_throughout_the_assumed_human_life_excludes_antecedent_merit_for_the_union alive united earns fromFirst antecedent⟩

/-- III.32.2, arg. 1. The gloss on Romans 11 distinguishes the world made by God from a world made of divine substance. The objector infers the formula concerning the Spirit is unavailable by treating its substantial meaning as its only possible meaning in this context. -/
theorem restricting_de_to_material_source_would_exclude_the_formula_about_the_holy_spirit
    {P : Type}
    (formula suppliesSubstance : P → Prop)
    (spirit : P)
    (immaterial : ¬ suppliesSubstance spirit)
    (univocal : ∀ p, formula p → suppliesSubstance p) :
    ¬ formula spirit := fun said => immaterial (univocal _ said)

/-- III.32.2, ad 1. Aquinas allows an efficient relation of the body to the Spirit and consubstantiality of the person with the Spirit. The body lacks the latter relation. Applying the principal distinction leaves the personal formula available without ascribing divine substance to bodily material. -/
theorem the_bodys_efficient_source_and_the_sons_consubstantiality_can_support_distinct_uses_of_from
    {E : Type}
    (spirit body son : E)
    (forms sameSubstance : E → E → Prop)
    (agency : forms spirit body)
    (personal : sameSubstance son spirit)
    (bodily : ¬ sameSubstance body spirit) :
    ((∃ x, forms spirit x) ∧ sameSubstance son spirit) ∧ ¬ sameSubstance body spirit := ⟨Aquinas.Tertia.efficiency_and_consubstantiality_can_be_predicated_in_distinct_respects E spirit body son forms sameSubstance agency personal,bodily⟩

/-- III.32.2, arg. 2. The confession transmitted under Jerome denies that the Spirit replaced corporeal seed. The objector requires every active principle from which conception can be predicated to be such a material contribution. -/
theorem the_denial_of_material_seed_excludes_a_formative_principle_only_if_every_formative_principle_is_material_seed
    {P : Type}
    (activeSource materialSeed : P → Prop)
    (spirit : P)
    (confession : ¬ materialSeed spirit)
    (likeness : ∀ p, activeSource p → materialSeed p) :
    ¬ activeSource spirit := fun act => confession (likeness _ act)

/-- III.32.2, ad 2. Chrysostom and Damascene use a comparison to seed. Aquinas takes the comparison to concern formative power and the expression denied in the confession to concern material substance transformed. One can therefore affirm the comparison in its specified respect and deny material transformation. -/
theorem the_analogy_of_seed_can_concern_active_power_while_the_denial_concerns_substance_that_changes
    {P : Type}
    (forms byAnalogy material transmuted : P → Prop)
    (spirit : P)
    (operation : forms spirit)
    (analogy : ∀ p, forms p → byAnalogy p)
    (physical : ∀ p, material p → transmuted p)
    (immutable : ¬ transmuted spirit) :
    byAnalogy spirit ∧ ¬ material spirit := ⟨analogy _ operation,fun m => immutable (physical _ m)⟩

/-- III.32.2, arg. 3. The objector takes Mary and the Spirit as two sources for one body and argues to a mixture. This follows under a premise that both expressions indicate material contributions, not merely from the repetition of the preposition. -/
theorem the_objection_from_mixture_needs_both_sources_to_be_material_constituents
    {P : Type}
    (material : P → Prop)
    (mixed : P → P → Prop)
    (mary spirit : P)
    (maternal : material mary)
    (proposed : material spirit)
    (blending : ∀ a b, material a → material b → mixed a b) :
    mixed mary spirit := blending _ _ maternal proposed

/-- III.32.2, ad 3. Augustine distinguishes Mary as the source of the material from the Spirit as the efficient agent. A mixture would require both to supply its material. The reply rules out that inference while retaining the two source attributions. -/
theorem conceived_of_mary_and_of_the_spirit_does_not_entail_a_mixture_of_material_constituents
    {P : Type}
    (material efficient : P → Prop)
    (mixed : P → P → Prop)
    (mary spirit : P)
    (mother : material mary)
    (agent : efficient spirit ∧ ¬ material spirit)
    (blend : ∀ a b, mixed a b → material a ∧ material b) :
    (material mary ∧ efficient spirit) ∧ ¬ mixed mary spirit := ⟨⟨mother,agent.1⟩,fun h => agent.2 (blend _ _ h).2⟩

/-- III.32.2, s. c.. Matthew 1 reports Mary found with child of the Holy Spirit. Both descriptions are given of one reported event; the distinction of causal respects is supplied in the following answer. -/
theorem matthew_locates_the_maternal_and_spiritual_descriptions_in_one_reported_conception
    {E : Type}
    (inMary ofSpirit : E → Prop)
    (conception : E)
    (matthew : inMary conception ∧ ofSpirit conception) :
    ∃ e, inMary e ∧ ofSpirit e := ⟨conception,matthew⟩

end Aquinas.OneDivineOperationMissionAndTheMeaningOfFrom
