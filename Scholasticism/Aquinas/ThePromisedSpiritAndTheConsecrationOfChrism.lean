import Scholasticism.Aquinas.TheOrdersOfReceptionPerfectionAndNecessity
import Scholasticism.Lombard.BaptismalMinistryAndConfirmationArguments
import Scholasticism.Aquinas.RemovingAnObstacleAndDistinguishingTheOfficesOfTeachers

namespace Aquinas.ThePromisedSpiritAndTheConsecrationOfChrism

/-- III.72.1, arg. 1. The objection joins a theological principle about efficacy to silence about an explicit institution. The application of III.64.2 displays the completeness assumption needed for the argument. -/
theorem requiring_explicit_scriptural_institution_for_an_efficacious_sacrament_excludes_confirmation_on_the_objections_reading
    {R : Type}
    (rite : R)
    (explicitText instituted efficacious : R → Prop)
    (silence : ¬ explicitText rite)
    (completeness : ∀ r, instituted r → explicitText r)
    (institution : ∀ r, efficacious r → instituted r) :
    ¬ efficacious rite := fun h => Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower.identifying_divine_institution_with_explicit_scriptural_mention_would_exclude_an_unrecorded_practice rite explicitText instituted silence completeness (institution _ h)

/-- III.72.1, ad 1. John 16 gives a promise and John 7 delays the gift until glorification. Aquinas recognizes institution by promise. The earlier criterion on sacramental power independently rules out both proposed created institutors. -/
theorem a_later_council_and_the_apostles_are_excluded_as_principal_institutors_on_the_criterion_of_excellence
    {P : Type}
    (christ council apostles : P)
    (institutes givesPower : P → Prop)
    (later : council ≠ christ)
    (delegates : apostles ≠ christ)
    (cause : ∀ x, institutes x → givesPower x)
    (excellence : ∀ x, givesPower x → x = christ) :
    ¬ institutes council ∧ ¬ institutes apostles := ⟨Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower.the_author_of_the_power_provides_the_criterion_for_institution_of_an_efficacious_sign christ council institutes givesPower later cause excellence,Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower.the_author_of_the_power_provides_the_criterion_for_institution_of_an_efficacious_sign christ apostles institutes givesPower delegates cause excellence⟩

/-- III.72.1, arg. 2. The cloud and sea, food and drink in 1 Corinthians 10 supply examples. To exclude confirmation by the lack of a corresponding Old Law rite requires a figure for each sacrament. -/
theorem pauls_examples_of_prefiguration_support_the_exclusion_only_with_a_universal_requirement
    {R : Type}
    (confirmation washing food : R)
    (figure sacrament : R → Prop)
    (examples : figure washing ∧ figure food)
    (absence : ¬ figure confirmation)
    (exhaustive : ∀ x, sacrament x → figure x) :
    (figure washing ∧ figure food) ∧ ¬ sacrament confirmation := ⟨examples,fun h => absence (exhaustive _ h)⟩

/-- III.72.1, ad 2. Aquinas reads Hebrews 7:19 as excluding a corresponding fulfillment under the Old Law. The proof concerns equivalence in perfecting efficacy. A prior scriptural image with a different effect is left open. -/
theorem a_rite_of_fullness_lacks_an_old_law_counterpart_on_the_premise_that_the_earlier_law_brought_nothing_to_perfection
    {R : Type}
    (old counterpart perfects : R → Prop)
    (limit : ∀ r, old r → ¬ perfects r)
    (force : ∀ r, counterpart r → perfects r) :
    ¬ (∃ r, old r ∧ counterpart r) := by rintro ⟨r,ancient,correspondence⟩; exact limit r ancient (force r correspondence)

/-- III.72.1, arg. 3. The earlier counterexample concerning the other rites applies here to confirmation. To go on to deny its sacramental character would require the further rule that every sacrament is indispensable to each individual. -/
theorem the_saved_baptized_child_without_confirmation_refutes_the_indispensability_assumed_by_the_objection
    {P : Type}
    (child : P)
    (saved baptized confirmed : P → Prop)
    (infant : saved child ∧ baptized child ∧ ¬ confirmed child) :
    (saved child ∧ baptized child) ∧ ¬ (∀ p, saved p → confirmed p) := Aquinas.TheOrdersOfReceptionPerfectionAndNecessity.a_baptized_child_who_attains_salvation_without_the_other_rites_refutes_their_universal_individual_necessity child saved baptized confirmed infant

/-- III.72.1, ad 3. Aquinas applies the distinction between strict necessity and a help to the perfection of the end. He qualifies the possible omission by excluding contempt. The proof here isolates the distinction between the two sorts of means. -/
theorem a_help_toward_spiritual_perfection_can_be_necessary_in_one_respect_although_an_infant_can_attain_the_end_without_it
    {M : Type}
    (confirmation : M)
    (improves indispensable superfluous : M → Prop)
    (facts : improves confirmation ∧ ¬ indispensable confirmation)
    (purpose : ∀ m, improves m → ¬ superfluous m) :
    (¬ indispensable confirmation ∧ ¬ superfluous confirmation) ∧ ¬ (∀ m, indispensable m ∨ superfluous m) := Aquinas.TheOrdersOfReceptionPerfectionAndNecessity.a_means_that_improves_the_journey_can_have_a_purpose_although_the_destination_is_attainable_without_it confirmation improves indispensable superfluous facts purpose

/-- III.72.1, arg. 4. The objection reads conformity as imitation of the author’s own prior reception. The argument from the absence of a record needs an additional premise concerning how such an imitation is warranted. -/
theorem conformity_would_require_a_record_of_christs_reception_only_if_every_conformity_imitated_his_reception_of_the_same_rite
    {R : Type}
    (confirmation : R)
    (conformity imitation recorded : R → Prop)
    (silence : ¬ recorded confirmation)
    (imitationRule : ∀ r, conformity r → imitation r)
    (evidence : ∀ r, imitation r → recorded r) :
    ¬ conformity confirmation := fun h => silence (evidence _ (imitationRule _ h))

/-- III.72.1, ad 4. Using III.34.1, Christ already has the fullness to which a recipient is conformed. Given the first instant precedes the manifestation, the manifestation cannot be the first possession. -/
theorem fullness_from_personal_union_precedes_its_manifestation_at_the_jordan
    {T : Type}
    (conception jordan : T)
    (united full : T → Prop)
    (before : T → T → Prop)
    (union : united conception)
    (grace : ∀ t, united t → full t)
    (order : before conception jordan) :
    full conception ∧ ¬ (∀ t, before t jordan → ¬ full t) := by
  have early := Aquinas.Tertia.personal_union_at_conception_places_the_fullness_of_grace_there T conception united full union grace
  exact ⟨early,fun h => h _ order early⟩

/-- III.72.1, s. c.. The letter attributed to Melchiades answers a question about relative greatness. The two effects specified in the adjoining testimony supply different standards of priority, as Lombard IV.7 also observes. Numerical ranks represent just the opposed comparisons. -/
theorem the_two_great_sacraments_in_the_letter_cannot_be_ranked_by_a_single_order_of_strength_and_remission
    {R : Type}
    (baptism confirmation : R)
    (strength remission : R → Nat)
    (growth : strength baptism < strength confirmation)
    (pardon : remission confirmation < remission baptism) :
    ¬ (∀ x y, strength x < strength y → remission x < remission y) := Lombard.superiority_for_strengthening_is_compatible_with_baptisms_priority_for_remission baptism confirmation strength remission growth pardon

/-- III.72.2, arg. 1. The apostles receive the promised gift without anointing. A universal material condition for the gift is thereby refuted. An inference against the matter of the ordinary sacrament requires identification of every gift with its ordinary administration. -/
theorem the_pentecost_instance_defeats_a_requirement_of_chrism_for_every_gift_of_the_spirit
    {E : Type}
    (pentecost : E)
    (receives chrism : E → Prop)
    (gift : receives pentecost)
    (mode : ¬ chrism pentecost) :
    ¬ (∀ e, receives e → chrism e) := fun h => mode (h _ gift)

/-- III.72.2, ad 1. Acts 11:15 reports the Spirit descending as Peter began to speak. The divine sign can stand beside an ordinary rule requiring chrism where such a sign is absent. The distinction is consistent with the effect being received in both cases. -/
theorem peter_speaking_before_the_spirit_fell_supplies_an_extraordinary_case_outside_the_ordinary_material_rule
    {E : Type}
    (speech ordinary : E)
    (receives chrism sign : E → Prop)
    (peter : receives speech ∧ sign speech ∧ ¬ chrism speech)
    (usual : receives ordinary ∧ ¬ sign ordinary)
    (rule : ∀ e, receives e → ¬ sign e → chrism e) :
    (sign speech ∧ ¬ chrism speech) ∧ chrism ordinary ∧ ¬ (∀ e, receives e → chrism e) := ⟨peter.2,rule _ usual.1 usual.2,fun h => peter.2.2 (h _ peter.1)⟩

/-- III.72.2, arg. 2. The objection likens the perfecting rite to the perfected one. It reaches the proposed exclusion of composite chrism if the former must share the simplicity of the latter. -/
theorem the_inference_from_water_to_a_simple_confirmatory_matter_requires_preservation_of_material_simplicity_under_perfection
    {R : Type}
    (baptism confirmation : R)
    (simple composite : R → Prop)
    (water : simple baptism)
    (likeness : simple baptism → simple confirmation)
    (exclusion : ∀ r, simple r → ¬ composite r) :
    ¬ composite confirmation := exclusion _ (likeness water)

/-- III.72.2, ad 2. Wisdom 7 and 1 Corinthians 12 are read together. Distinct operations attributable to one Spirit refute the inference from unity of source to uniqueness of operation. The choice of a composite sign then expresses this plurality. -/
theorem one_spirit_can_be_the_source_of_distinct_gifts_and_so_supply_a_rationale_for_composite_signification
    {G S : Type}
    (first second : G)
    (spirit : S)
    (source : G → S)
    (gifts : first ≠ second)
    (one : source first = spirit)
    (same : source second = spirit) :
    source first = source second ∧ ¬ (∀ x y, source x = source y → x = y) := by
  have e := one.trans same.symm
  exact ⟨e,fun h => gifts (h _ _ e)⟩

/-- III.72.2, arg. 3. The objection invokes nut oil as another usable liquid. Its force turns on making that capacity sufficient to determine the material. -/
theorem several_substances_capable_of_anointing_exclude_uniqueness_if_anointing_ability_alone_determines_admissibility
    {O : Type}
    (olive nut : O)
    (anoints apt : O → Prop)
    (different : nut ≠ olive)
    (alternative : anoints nut)
    (adequacy : ∀ x, anoints x → apt x) :
    apt nut ∧ ¬ (∀ x, apt x → x = olive) := ⟨adequacy _ alternative,fun h => different (h _ (adequacy _ alternative))⟩

/-- III.72.2, ad 3. Aquinas invokes olive foliage and its customary standing among oils to specify the apt matter more closely. Those premises about symbolic fitness and usage have a different scope from the objection’s physical capacity for anointing. -/
theorem a_liquid_can_share_anointing_capacity_without_sharing_the_further_symbolic_properties_assigned_to_olive_oil
    {O : Type}
    (olive nut : O)
    (anoints associated : O → Prop)
    (oliveOil : anoints olive ∧ associated olive)
    (nutOil : anoints nut ∧ ¬ associated nut) :
    (anoints olive ∧ anoints nut) ∧ ¬ (∀ x, anoints x → associated x) := ⟨⟨oliveOil.1,nutOil.1⟩,fun h => nutOil.2 (h _ nutOil.1)⟩

/-- III.72.2, arg. 4. Olive oil and especially balsam are unavailable locally in some places. Taking universal local supply as a condition on all fitting sacramental matter excludes this mixture. -/
theorem the_objection_from_scarcity_transfers_baptisms_universal_local_availability_condition_to_confirmation
    {L : Type}
    (place : L)
    (localSupply : L → Prop)
    (suitable : Prop)
    (scarcity : ¬ localSupply place)
    (standard : suitable → ∀ l, localSupply l) :
    ¬ suitable := fun h => scarcity (standard h place)

/-- III.72.2, ad 4. Aquinas distinguishes what is to be found everywhere from what can be carried everywhere with ease. This distinction is grounded in the different necessity assigned to baptism and confirmation. -/
theorem transportability_can_satisfy_a_distribution_requirement_in_a_place_without_local_production
    {L : Type}
    (remote : L)
    (found deliverable : L → Prop)
    (transport : ∀ l, deliverable l)
    (scarcity : ¬ found remote) :
    (∀ l, deliverable l) ∧ ¬ (∀ l, deliverable l → found l) := ⟨transport,fun h => scarcity (h _ (transport _))⟩

/-- III.72.2, s. c.. Gratian’s first clause restricts presbyters; the second expressly names the bishop’s later confirmation. The positive inference about the material rests on the rite referred to by the prohibition and its sequel. -/
theorem the_gregorian_canon_identifies_chrism_in_a_reservation_of_ministry_without_prohibiting_its_use_by_the_bishop
    {M : Type}
    (bishop presbyter : M)
    (maySign usesChrism : M → Prop)
    (office : maySign bishop)
    (reservation : ¬ maySign presbyter)
    (material : ∀ m, maySign m → usesChrism m) :
    (maySign bishop ∧ usesChrism bishop) ∧ bishop ≠ presbyter := ⟨⟨office,material _ office⟩,fun eqn => reservation (eqn ▸ office)⟩

/-- III.72.3, arg. 1. The objection reasons from a baptism possible without preliminary blessing despite full remission. Its conclusion about prior consecration of chrism needs a transfer between two different sacramental materials. -/
theorem transferring_baptisms_emergency_exception_to_chrism_requires_a_common_preparation_condition
    {R : Type}
    (baptism confirmation : R)
    (priorRequired : R → Prop)
    (emergency : ¬ priorRequired baptism)
    (transfer : priorRequired confirmation → priorRequired baptism) :
    ¬ priorRequired confirmation := fun h => emergency (transfer h)

/-- III.72.3, arg. 2. An objector reads the verbal consecration during administration as already providing what an earlier consecration would provide. The rule against consecrating twice requires identity in what those acts do. -/
theorem the_objection_from_augustines_word_and_element_repeats_a_consecration_only_on_the_assumption_of_one_identical_function
    {A F : Type}
    (previous spoken : A)
    (office : A → F)
    (duplicates : A → A → Prop)
    (same : office previous = office spoken)
    (criterion : ∀ a b, office a = office b → duplicates a b) :
    duplicates previous spoken := criterion _ _ same

/-- III.72.3, ad 2. Aquinas compares preparation and application. A prepared material in reserve lacks the motion of application. III.62.4 independently shows why an instrumental effect can belong to the use of that material without already taking place in reserve. -/
theorem the_formation_of_an_instrument_can_precede_its_exercise_through_the_principal_agent
    {T : Type}
    (use reserve : T)
    (blessed applied acting : T → Prop)
    (later : blessed use ∧ applied use)
    (efficacy : ∀ t, blessed t → applied t → acting t)
    (earlier : blessed reserve ∧ ¬ applied reserve)
    (requirement : ∀ t, acting t → applied t) :
    (blessed reserve ∧ ¬ acting reserve) ∧ acting use := by
  have stages := Aquinas.SacramentalPowerFromThePassionAndTheFaithOfTheFathers.the_ministers_use_under_christs_blessing_supplies_the_occasion_of_an_instruments_power use reserve blessed applied acting later efficacy earlier.2 requirement
  exact ⟨⟨earlier.1,stages.2⟩,stages.1⟩

/-- III.72.3, arg. 3. The objection transfers the end of consecration, attainment of grace, to the material’s personal capacity to receive grace. -/
theorem requiring_every_consecrated_thing_to_receive_grace_as_its_subject_would_exclude_chrism
    {E : Type}
    (chrism : E)
    (receives consecrated : E → Prop)
    (inanimate : ¬ receives chrism)
    (subjectReading : ∀ e, consecrated e → receives e) :
    ¬ consecrated chrism := fun h => inanimate (subjectReading _ h)

/-- III.72.3, ad 3. Aquinas distinguishes the recipient of sanctifying grace from the instrument directed to that gift. The incarnate Christ or the ecclesial minister acting in his person prepares the material in this latter respect. -/
theorem the_matter_transmits_the_gift_to_a_recipient_and_can_therefore_be_consecrated_in_its_instrumental_capacity
    {E : Type}
    (chrism person : E)
    (instrument receives : E → Prop)
    (serves : E → E → Prop)
    (application : serves chrism person)
    (use : ∀ m p, serves m p → instrument m ∧ receives p)
    (subjectLimit : ¬ receives chrism) :
    (instrument chrism ∧ receives person) ∧ chrism ≠ person ∧ ¬ (∀ x, instrument x → receives x) := by
  have pair := use _ _ application
  exact ⟨pair,fun eqn => subjectLimit (eqn ▸ pair.2),fun h => subjectLimit (h _ pair.1)⟩

/-- III.72.3, s. c.. Innocent permits presbyteral anointing with episcopally consecrated material, reserving the signing of the forehead. The material condition can therefore hold even when the second ministerial permission does not. -/
theorem the_letter_to_decentius_distinguishes_permission_to_anoint_with_consecrated_chrism_from_permission_to_seal_the_forehead
    {M : Type}
    (presbyter : M)
    (mayAnoint consecratedMaterial maySeal : M → Prop)
    (licence : mayAnoint presbyter)
    (conditionOnUse : ∀ m, mayAnoint m → consecratedMaterial m)
    (reservation : ¬ maySeal presbyter) :
    (mayAnoint presbyter ∧ consecratedMaterial presbyter) ∧ ¬ (∀ m, consecratedMaterial m → maySeal m) := ⟨⟨licence,conditionOnUse _ licence⟩,fun h => reservation (h _ (conditionOnUse _ licence))⟩

end Aquinas.ThePromisedSpiritAndTheConsecrationOfChrism
