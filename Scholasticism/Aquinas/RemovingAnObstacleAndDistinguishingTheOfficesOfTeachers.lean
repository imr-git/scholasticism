import Scholasticism.Aquinas.TeachingBeforeProfessionAndTheMeaningOfPreparation

namespace Aquinas.RemovingAnObstacleAndDistinguishingTheOfficesOfTeachers

/-- III.71.3, arg. 1. The objector supposes a child who dies before baptism. From the absence of the saving effect of baptism in the case as posed, the absence of every benefit follows only if any effect of the preparation would already entail that full effect. -/
theorem the_absence_of_full_regeneration_after_preparation_does_not_exclude_a_lesser_effect_without_a_further_premise
    {P : Type}
    (child : P)
    (prepared benefited fullyRegenerated : P → Prop)
    (caseGiven : prepared child ∧ ¬ fullyRegenerated child)
    (transfer : ∀ p, benefited p → fullyRegenerated p) :
    prepared child ∧ ¬ benefited child := ⟨caseGiven.1,fun h => caseGiven.2 (transfer _ h)⟩

/-- III.71.3, ad 1. Aquinas distinguishes release from an impediment to reception from forgiveness itself. Against Praepositinus he adds that complete deprivation of vision is not measured by degrees. The model isolates the first distinction and the logical limit of changing a preparation while the specified final deprivation is the same. -/
theorem removing_an_obstacle_to_forgiveness_does_not_itself_remit_guilt_or_yield_a_lesser_degree_of_the_same_total_privation
    {P D : Type}
    (prepared other : P)
    (clearsObstacle pardoned : P → Prop)
    (deprivation : P → D)
    (preparation : clearsObstacle prepared ∧ ¬ pardoned prepared)
    (sameLoss : deprivation prepared = deprivation other) :
    ¬ (∀ p, clearsObstacle p → pardoned p) ∧ deprivation prepared = deprivation other := ⟨fun h => preparation.2 (h _ preparation.1),sameLoss⟩

/-- III.71.3, arg. 2. The objection states the conditions sign and cause without qualifying what effect is caused. Its consequence lays bare the generality which the response restricts. -/
theorem calling_every_efficacious_sign_a_sacrament_would_include_every_preparatory_rite_that_achieves_anything
    {R : Type}
    (prep : R)
    (sign hasEffect sacrament : R → Prop)
    (observance : sign prep ∧ hasEffect prep)
    (broad : ∀ r, sign r → hasEffect r → sacrament r) :
    sacrament prep := broad _ observance.1 observance.2

/-- III.71.3, ad 2. Aquinas reserves sacrament here for an institution producing the principal grace by which a fault is remitted or a defect supplied. The prior proposition about removing an obstacle supplies the counterexample to classifying every such change as regeneration. Lombard IV.6 c.7 uses the same terminological qualification. -/
theorem sacramentals_can_effect_a_preparation_without_achieving_the_principal_effect_which_defines_the_sacrament
    {R : Type}
    (prep : R)
    (removesObstacle providesPrincipal isSacrament : R → Prop)
    (work : removesObstacle prep)
    (limit : ¬ providesPrincipal prep)
    (definitionGiven : ∀ r, isSacrament r → providesPrincipal r) :
    ¬ isSacrament prep ∧ ¬ (∀ r, removesObstacle r → providesPrincipal r) := ⟨fun h => limit (definitionGiven _ h),Aquinas.Tertia.removal_of_an_impediment_can_be_an_effect_distinct_from_regeneration R prep removesObstacle providesPrincipal work limit⟩

/-- III.71.3, arg. 3. The objector invokes the need of disposed matter for a form and supposes the outward preparation is that indispensable disposition. An admitted recipient without the outward preparatory rite defeats that identification. -/
theorem a_preparation_needed_like_an_indispensable_material_disposition_would_be_present_in_every_fruitful_reception
    {P : Type}
    (exceptionGiven : P)
    (receives prepared : P → Prop)
    (caseGiven : receives exceptionGiven ∧ ¬ prepared exceptionGiven) :
    ¬ (∀ p, receives p → prepared p) := fun h => caseGiven.2 (h _ caseGiven.1)

/-- III.71.3, ad 3. The reply identifies faith and intention as the adequate disposition, personally for an adult and ecclesially for an infant. A preparation may remove obstacles without being a necessary condition for every valid baptism. Aquinas still calls for supplying omitted observances afterward. The Master’s corresponding validity lemma supplies the formal limit. -/
theorem the_validity_of_a_baptism_in_necessity_does_not_remove_the_ordinary_reason_for_the_preparations
    {C : Type}
    (urgent : C)
    (valid preliminaries : C → Prop)
    (emergency : valid urgent)
    (omission : ¬ preliminaries urgent) :
    ¬ (∀ c, valid c → preliminaries c) := Lombard.a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism urgent valid preliminaries emergency omission

/-- III.71.3, arg. 4. The objection reasons backward from post-baptismal observances. If every subsequent effect repaired a deficiency in the initial gift, a gift complete at reception could have no such subsequent effect. -/
theorem the_completeness_of_a_prior_gift_would_exclude_a_later_effect_if_every_later_effect_were_completion_of_the_gift
    {G : Type}
    (grace : G)
    (complete supplemented laterEffect : G → Prop)
    (fullness : complete grace)
    (need : ∀ g, supplemented g → ¬ complete g)
    (identity : ∀ g, laterEffect g → supplemented g) :
    ¬ laterEffect grace := fun h => need _ (identity _ h) fullness

/-- III.71.3, ad 4. The reply distinguishes an anointing to which it attributes preservation from clothing that signifies newness of life. The latter need not produce an effect of the same kind. The completeness of what is preserved does not bar subsequent conservation. -/
theorem preserving_an_already_possessed_gift_and_signifying_it_are_distinct_post_baptismal_offices
    {R : Type}
    (anointing clothing : R)
    (preserves signifies : R → Prop)
    (after : preserves anointing ∧ signifies clothing)
    (pureSign : ¬ preserves clothing) :
    (preserves anointing ∧ signifies clothing) ∧ anointing ≠ clothing ∧ ¬ (∀ r, signifies r → preserves r) := ⟨after,fun eqn => pureSign (eqn ▸ after.1),fun h => pureSign (h _ after.2)⟩

/-- III.71.3, s. c.. The counterauthority cites the sermon on the Creed. Its next sentence expressly distinguishes the good nature God created in the child from what is addressed in the rite. Lombard IV.6 c.7 transmits the same distinction. Aquinas then argues from the significance of the Church’s imperative language to an intended preparatory effect. -/
theorem the_child_can_benefit_from_the_liturgical_petition_without_being_its_adversarial_object
    {P R : Type}
    (child adversary : P)
    (rite : R)
    (helps addresses : R → P → Prop)
    (createdGood : P → Prop)
    (good : createdGood child)
    (recipient : helps rite child)
    (directed : addresses rite adversary)
    (distinction : ¬ addresses rite child) :
    (createdGood child ∧ helps rite child ∧ ¬ addresses rite child) ∧ (addresses rite adversary ∧ child ≠ adversary) ∧ ¬ (∀ p, helps rite p → addresses rite p) := Lombard.the_child_benefiting_from_exorcism_is_distinct_from_the_adversarial_power_against_which_it_is_directed child adversary rite helps addresses createdGood good recipient directed distinction

/-- III.71.3, co.. Cyprian’s letter to Magnus compares resistance before the water with Pharaoh and the sea. Aquinas applies it to the guilt and debt which he says endure until baptism, while allowing a prior removal of obstacles to reception. Rabanus separately explains the candidate’s receptive capacities. These are distinct stages in the argument. -/
theorem cyprians_image_of_pharaoh_at_the_water_allows_preparatory_help_with_the_continuing_need_for_baptismal_remission
    {T : Type}
    (preparation baptism : T)
    (ready atFault : T → Prop)
    (prior : ready preparation ∧ atFault preparation)
    (washing : ¬ atFault baptism) :
    (ready preparation ∧ atFault preparation) ∧ preparation ≠ baptism ∧ ¬ (∀ t, ready t → ¬ atFault t) := Aquinas.TeachingBeforeProfessionAndTheMeaningOfPreparation.removing_an_obstacle_to_receiving_the_rite_and_removing_a_bar_to_glory_have_distinct_objects preparation baptism ready atFault prior washing

/-- III.71.4, arg. 1. The objection cites the fifth chapter of the Ecclesiastical Hierarchy on the work of ministers. From a subordinate minister having a role one cannot infer exclusive jurisdiction without an additional premise excluding principal agency. -/
theorem the_ministers_office_concerning_candidates_excludes_the_priests_office_only_if_the_two_forms_of_agency_are_exclusive
    {A : Type}
    (act : A)
    (entrustedToMinister entrustedToPriest : A → Prop)
    (dionysius : entrustedToMinister act)
    (exclusivity : ∀ a, entrustedToMinister a → ¬ entrustedToPriest a) :
    ¬ entrustedToPriest act := exclusivity _ dionysius

/-- III.71.4, ad 1. Aquinas identifies different modes of participation in the same work. If ministers cooperate with a priest in a shared task, an absolute exclusion of the priest from every task carried out by a minister is false. -/
theorem instrumental_ministry_is_compatible_with_a_principal_charge_over_the_same_action
    {A : Type}
    (act : A)
    (subordinate principal : A → Prop)
    (cooperation : subordinate act ∧ principal act) :
    ¬ (∀ a, subordinate a → ¬ principal a) := fun h => h _ cooperation.1 cooperation.2

/-- III.71.4, arg. 2. The objection adduces readers and deacons as readers of Scripture and the office description transmitted under Isidore’s name. Each provides a premise about participation; neither alone reserves the whole ministry. -/
theorem recitation_of_scripture_and_the_assigned_work_of_an_exorcist_establish_participation_but_exclude_the_priest_only_under_an_exclusive_rule
    {A : Type}
    (teaching preparation : A)
    (assigned priestly : A → Prop)
    (offices : assigned teaching ∧ assigned preparation)
    (exclusion : ∀ a, assigned a → ¬ priestly a) :
    ¬ priestly teaching ∧ ¬ priestly preparation := ⟨exclusion _ offices.1,exclusion _ offices.2⟩

/-- III.71.4, ad 2. The two lower offices prepare different aspects of reception. The priest’s principal charge permits both instrumental contributions as established in the article’s central argument. -/
theorem the_distinct_work_of_reader_and_exorcist_can_converge_in_the_same_principal_ministry
    {P : Type}
    (reader exorcist priest : P)
    (serves : P → P → Prop)
    (reading : serves reader priest)
    (preparation : serves exorcist priest) :
    ∃ p, serves reader p ∧ serves exorcist p := Aquinas.Tertia.different_preparatory_offices_can_contribute_to_one_principal_ministry P reader exorcist priest serves reading preparation

/-- III.71.4, arg. 3. The objection invokes the Dionysian power of perfecting. Its conclusion depends on identifying every kind of teaching with the instruction that belongs to a bishop by office. -/
theorem equating_every_instruction_with_the_perfecting_teaching_attributed_to_bishops_would_reserve_even_the_rudiments_to_bishops
    {A : Type}
    (initial : A)
    (teaches perfects episcopal : A → Prop)
    (rudiments : teaches initial)
    (identity : ∀ a, teaches a → perfects a)
    (officeRule : ∀ a, perfects a → episcopal a) :
    episcopal initial := officeRule _ (identity _ rudiments)

/-- III.71.4, ad 3. Aquinas assigns invitation to faith widely, the basic instruction of a candidate primarily to the priest, instruction in Christian conduct to sponsors, and the deeper mysteries and perfection to the bishop by office. Thus distinct proper offices can all instantiate teaching without being interchangeable. -/
theorem the_distinction_of_four_kinds_of_teaching_prevents_the_reservation_of_every_instruction_to_a_bishop
    {A : Type}
    (invitation rudiments conduct mysteries : A)
    (canBeTaughtByAnyFaithful priestly sponsorial episcopalByOffice taught : A → Prop)
    (kinds : canBeTaughtByAnyFaithful invitation ∧ priestly rudiments ∧ sponsorial conduct ∧ episcopalByOffice mysteries)
    (teaching : taught conduct)
    (different : ¬ episcopalByOffice conduct) :
    (canBeTaughtByAnyFaithful invitation ∧ priestly rudiments ∧ sponsorial conduct ∧ episcopalByOffice mysteries) ∧ ¬ (∀ a, taught a → episcopalByOffice a) := ⟨kinds,fun h => different (h _ teaching)⟩

/-- III.71.4, s. c.. A canon attributed to Nicholas gives the priest the catechetical office. Gregory’s Gospel homily assigns priests a corresponding work in preparation. Together these deny a total exclusion of priests. The reply reserves particular modes of assistance to other ministers. -/
theorem the_two_authorities_assign_priests_a_role_in_teaching_and_preparation_without_excluding_subordinate_assistance
    {A : Type}
    (instruction preparation : A)
    (priestMay assist : A → Prop)
    (nicholas : priestMay instruction)
    (gregory : priestMay preparation)
    (lower : assist preparation) :
    (priestMay instruction ∧ priestMay preparation) ∧ ¬ (∀ a, assist a → ¬ priestMay a) := ⟨⟨nicholas,gregory⟩,fun h => h _ lower gregory⟩

end Aquinas.RemovingAnObstacleAndDistinguishingTheOfficesOfTeachers
