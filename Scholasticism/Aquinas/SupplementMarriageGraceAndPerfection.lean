import Scholasticism.Aquinas.SupplementMarriageSignAndInstitution

namespace Aquinas.Supplement

/-- ST Suppl. 42.3. The source of sanctification in Hugh’s account (objection 1). -/
theorem lack_of_an_essential_nuptial_consecration_would_exclude_grace_if_only_such_a_consecration_sanctified
    (E : Type)
    (marriage : E)
    (hasEssentialConsecration confersGrace : E → Prop)
    (absence : ¬ hasEssentialConsecration marriage)
    (exclusiveReading : ∀ x, confersGrace x → hasEssentialConsecration x)
    : ¬ confersGrace marriage := fun h => absence (exclusiveReading marriage h)

/-- ST Suppl. 42.3. Human acts, words and grace (objection 2). -/
theorem two_denials_of_immediate_grace_causation_exclude_grace_only_if_every_possible_cause_is_one_of_those_immediate_causes
    (E : Type)
    (act words : E)
    (directlyCausesGrace : E → Prop)
    (graceGiven : Prop)
    (antiPelagian : ¬ directlyCausesGrace act)
    (spokenConsent : ¬ directlyCausesGrace words)
    (exhaustive : graceGiven → directlyCausesGrace act ∨ directlyCausesGrace words)
    : ¬ graceGiven := fun h => (exhaustive h).elim antiPelagian spokenConsent

/-- ST Suppl. 42.3. A treatment and a universal obligation (objection 3). -/
theorem a_common_wound_would_require_everyone_to_marry_if_marriage_were_the_sole_adequate_remedy
    (E : Type)
    (wounded mustMarry : E → Prop)
    (marriageTreatsWound : Prop)
    (allWounded : ∀ x, wounded x)
    (proposedRemedy : marriageTreatsWound)
    (monopoly : ∀ x, marriageTreatsWound → wounded x → mustMarry x)
    : ∀ x, mustMarry x := fun x => monopoly x proposedRemedy (allWounded x)

/-- ST Suppl. 42.3. Habit formation through repeated activity (objection 4). -/
theorem the_intensification_argument_excludes_a_remedy_only_if_the_same_act_intensifies_the_same_wound_in_the_same_respect
    (E : Type)
    (act : E)
    (exercisesDesire intensifiesWound offersRemedy : E → Prop)
    (exercise : exercisesDesire act)
    (growth : ∀ x, exercisesDesire x → intensifiesWound x)
    (opposition : ∀ x, intensifiesWound x → ¬ offersRemedy x)
    : ¬ offersRemedy act := opposition act (growth act exercise)

/-- ST Suppl. 42.3. Conversion of the definition (contrary argument 1). -/
theorem applying_the_converse_of_the_definition_yields_grace_causality_for_marriage
    (E : Type)
    (marriage : E)
    (sacrament sensibleSign causesGrace : E → Prop)
    (sacramentalStatus : sacrament marriage)
    (definitionAndDefined : ∀ x, sacrament x ↔ sensibleSign x ∧ causesGrace x)
    : causesGrace marriage := ((definitionAndDefined marriage).mp sacramentalStatus).2

/-- ST Suppl. 42.3. A remedy that actually restrains (contrary argument 2). -/
theorem augustines_remedial_description_requires_grace_given_the_stated_means_of_restraining_desire
    (E : Type)
    (marriage : E)
    (remedy restrains givesGrace : E → Prop)
    (augustine : remedy marriage)
    (efficacy : ∀ x, remedy x → restrains x)
    (means : ∀ x, restrains x → givesGrace x)
    : givesGrace marriage := means marriage (efficacy marriage augustine)

inductive MarriageGraceView where
  | signOnly | restraintWithoutAid | positiveAid
  deriving DecidableEq

def graceRestrainsInMarriage : MarriageGraceView → Bool
  | .signOnly => false
  | .restraintWithoutAid | .positiveAid => true

def graceAssistsMarriageOffice : MarriageGraceView → Bool
  | .signOnly | .restraintWithoutAid => false
  | .positiveAid => true

theorem only_the_third_reported_view_combines_restraint_by_grace_with_positive_aid_for_the_marital_office
    (view : MarriageGraceView) :
    (graceRestrainsInMarriage view = true ∧ graceAssistsMarriageOffice view = true ↔ view = .positiveAid) ∧
    ((graceRestrainsInMarriage view = true → graceAssistsMarriageOffice view = true) ↔
       view ≠ .restraintWithoutAid) := by
  cases view <;> decide

/-- ST Suppl. 42.3. From the capacity conferred to the assistance given. -/
theorem a_divinely_provided_aid_must_include_grace_when_the_office_requires_it_for_fitting_exercise
    (E F : Type)
    (marriageOffice : E)
    (entrusted : E → Prop)
    (supplied fits : E → F → Prop)
    (includesGrace : F → Prop)
    (divineInstitution : entrusted marriageOffice)
    (proportionateHelp : ∀ x, entrusted x → ∃ help, supplied x help ∧ fits x help)
    (necessityOfGrace : ∀ h, fits marriageOffice h → includesGrace h)
    : ∃ help, supplied marriageOffice help ∧ includesGrace help := (proportionateHelp marriageOffice divineInstitution).elim (fun help h => ⟨help, h.1, necessityOfGrace help h.2⟩)

/-- ST Suppl. 42.3. Christ’s Passion and nuptial efficacy (reply 1). -/
theorem the_comparison_with_baptism_allows_sanctification_to_depend_on_christ_without_a_priestly_consecration
    (E F : Type)
    (baptism marriage : E)
    (bodilyContact passion : F)
    (derivesFrom : E → F → Prop)
    (priestlyConsecrationEssential : E → Prop)
    (baptismalExample : derivesFrom baptism bodilyContact)
    (nuptialSign : derivesFrom marriage passion)
    (priestlyBlessing : ¬ priestlyConsecrationEssential marriage)
    : (∃ x y, derivesFrom x y) ∧ (∃ r, derivesFrom marriage r ∧ ¬ priestlyConsecrationEssential marriage) := ⟨⟨baptism, bodilyContact, baptismalExample⟩, ⟨passion, nuptialSign, priestlyBlessing⟩⟩

/-- ST Suppl. 42.3. The bond as an intermediate reality (reply 2). -/
theorem acts_and_words_may_directly_make_a_bond_which_is_dispositive_for_grace_through_divine_institution
    (E F : Type)
    (acts words : E)
    (bond : F)
    (constitutive : E → F → Prop)
    (divinelyInstituted disposesToGrace : F → Prop)
    (rite : constitutive acts bond ∧ constitutive words bond)
    (institution : divinelyInstituted bond)
    (disposition : ∀ r, divinelyInstituted r → disposesToGrace r)
    : ∃ r, constitutive acts r ∧ constitutive words r ∧ disposesToGrace r := ⟨bond, rite.1, rite.2, disposition bond institution⟩

/-- ST Suppl. 42.3. Different persons can use another remedy (reply 3). -/
theorem an_alternative_spiritual_remedy_defeats_the_inference_that_every_person_needing_a_remedy_must_marry
    (E F : Type)
    (unmarried : E)
    (spiritualExercises : F)
    (wounded marries : E → Prop)
    (effectiveFor : F → E → Prop)
    (wound : wounded unmarried)
    (vocation : ¬ marries unmarried)
    (spiritualRemedy : effectiveFor spiritualExercises unmarried)
    : (∃ person, wounded person ∧ ¬ marries person ∧ ∃ remedy, effectiveFor remedy person) ∧ ¬ (∀ p, wounded p → marries p) := ⟨⟨unmarried, wound, vocation, ⟨spiritualExercises, spiritualRemedy⟩⟩, fun h => vocation (h unmarried wound)⟩

/-- ST Suppl. 42.3. Three claims about restraint (reply 4). -/
theorem restraint_at_the_root_and_two_acts_of_remedy_can_be_distinguished_within_one_marriage
    (E : Type)
    (act : E)
    (graceAtRoot orderedByReason withinMarriage divertsFromWrong : E → Prop)
    (restrainsRoot honorableAct occasionsFewerWrongActs : E → Prop)
    (aspects : graceAtRoot act ∧ orderedByReason act ∧ withinMarriage act ∧ divertsFromWrong act)
    (graceRule : ∀ x, graceAtRoot x → restrainsRoot x)
    (marriageGoods : ∀ x, orderedByReason x → withinMarriage x → honorableAct x)
    (occasionRule : ∀ x, divertsFromWrong x → occasionsFewerWrongActs x)
    : restrainsRoot act ∧ honorableAct act ∧ occasionsFewerWrongActs act := ⟨graceRule act aspects.1, marriageGoods act aspects.2.1 aspects.2.2.1, occasionRule act aspects.2.2.2⟩

/-- ST Suppl. 42.4. The two in one flesh (objection 1). -/
theorem the_genesis_formula_would_make_consummation_constitutive_if_being_one_flesh_expressed_only_first_perfection
    (E : Type)
    (bond : E)
    (completeInBeing oneFlesh consummated : E → Prop)
    (institutionReadNarrowly : ∀ x, completeInBeing x → oneFlesh x)
    (physicalReading : ∀ x, oneFlesh x → consummated x)
    : completeInBeing bond → consummated bond := fun h => physicalReading bond (institutionReadNarrowly bond h)

/-- ST Suppl. 42.4. Signification and necessity (objection 2). -/
theorem the_significance_of_consummation_would_make_it_essential_if_every_signification_were_essential_to_constitution
    (E F : Type)
    (consummation : E)
    (bodilyConformity : F)
    (signifies : E → F → Prop)
    (essential : E → Prop)
    (lombard : signifies consummation bodilyConformity)
    (blanket : ∀ x y, signifies x y → essential x)
    : essential consummation := blanket consummation bodilyConformity lombard

/-- ST Suppl. 42.4. Having a bond and attaining its end (objection 3). -/
theorem procreation_requires_the_proper_act_but_its_necessity_for_constitution_requires_identifying_bond_and_attained_end
    (E : Type)
    (relation : E)
    (constituted attainedEnd consummated : E → Prop)
    (means : ∀ x, attainedEnd x → consummated x)
    (identification : ∀ x, constituted x → attainedEnd x)
    : constituted relation → consummated relation := fun h => means relation (identification relation h)

/-- ST Suppl. 42.4. Paul’s remedy and the exercise of marriage (objection 4). -/
theorem the_need_for_an_exercised_remedy_would_exclude_the_unconsummated_bond_if_no_remedy_were_given_by_grace
    (E : Type)
    (bond : E)
    (sacrament remedialByExercise consummated : E → Prop)
    (restriction : ∀ x, sacrament x → remedialByExercise x)
    (exercise : ∀ x, remedialByExercise x → consummated x)
    : sacrament bond → consummated bond := fun h => exercise bond (restriction bond h)

/-- ST Suppl. 42.4. The marriage in paradise (contrary argument 1). -/
theorem the_account_of_marriage_in_paradise_supplies_a_counterexample_to_necessary_prior_consummation
    (E : Type)
    (eden : E)
    (married consummated : E → Prop)
    (narrative : married eden ∧ ¬ consummated eden)
    : ¬ (∀ x, married x → consummated x) := fun h => narrative.2 (h eden narrative.1)

/-- ST Suppl. 42.4. The sanctity of Mary and Joseph’s marriage (contrary argument 2). -/
theorem the_more_holy_unconsummated_union_is_a_counterexample_to_consummation_as_a_condition_of_sanctity
    (E : Type)
    (union : E)
    (holy consummated : E → Prop)
    (lombardsExample : holy union ∧ ¬ consummated union)
    : ¬ (∀ x, holy x → consummated x) := fun h => lombardsExample.2 (h union lombardsExample.1)

/-- ST Suppl. 42.4. Knowing a thing from its operation (reply 1). -/
theorem an_operation_can_make_a_prior_capacity_known_without_first_constituting_that_capacity
    (E : Type)
    (relation : E)
    (hasCapacity hasOperated knownThroughAct : E → Prop)
    (capacity : hasCapacity relation)
    (act : hasOperated relation)
    (manifestation : ∀ x, hasCapacity x → hasOperated x → knownThroughAct x)
    : hasCapacity relation ∧ knownThroughAct relation := ⟨capacity, manifestation relation capacity act⟩

/-- ST Suppl. 42.4. Which reality consummation figures (reply 2). -/
theorem the_union_signified_by_consummation_falls_outside_the_necessity_rule_for_a_contained_reality
    (E F : Type)
    (consummation : E)
    (bodilyConformity : F)
    (signifies : E → F → Prop)
    (contained : F → Prop)
    (figure : signifies consummation bodilyConformity)
    (absent : ¬ contained bodilyConformity)
    (scope : ∀ y, signifies consummation y → y = bodilyConformity)
    : (∃ y, signifies consummation y) ∧ ¬ (∃ y, signifies consummation y ∧ contained y) := ⟨⟨bodilyConformity, figure⟩, fun h => h.elim (fun y hy => absent ((scope y hy.1) ▸ hy.2))⟩

/-- ST Suppl. 42.4. What necessity of a means proves (reply 3). -/
theorem necessity_as_a_means_to_an_end_leaves_room_for_an_established_bond_awaiting_its_operation
    (E : Type)
    (union : E)
    (constituted achievedEnd properAct : E → Prop)
    (bond : constituted union)
    (asYet : ¬ properAct union)
    (means : ∀ x, achievedEnd x → properAct x)
    : constituted union ∧ ¬ achievedEnd union := ⟨bond, fun h => asYet (means union h)⟩

/-- ST Suppl. 42.4. The prior availability of the remedy of grace (reply 4). -/
theorem the_grace_of_a_constituted_bond_can_supply_a_remedy_before_the_remedy_of_exercise
    (E : Type)
    (union : E)
    (constituted givesGrace operated remedyByGrace remedyByAct : E → Prop)
    (bond : constituted union ∧ givesGrace union)
    (asYet : ¬ operated union)
    (graceRemedy : ∀ x, givesGrace x → remedyByGrace x)
    (useRemedy : ∀ x, remedyByAct x → operated x)
    : constituted union ∧ remedyByGrace union ∧ ¬ remedyByAct union := ⟨bond.1, graceRemedy union bond.2, fun h => asYet (useRemedy union h)⟩

end Aquinas.Supplement
