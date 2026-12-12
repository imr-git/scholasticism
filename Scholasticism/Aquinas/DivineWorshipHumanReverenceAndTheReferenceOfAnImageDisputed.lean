import Scholasticism.Aquinas.SignsOfHonorAndExcellenceInAParticularRespectDisputed

namespace Aquinas.DivineWorshipHumanReverenceAndTheReferenceOfAnImageDisputed

/-- II-II.103.3, arg. 1. The objection cites a psalm gloss on God as lord by power and God as creator. Inferring identity of two virtues from their applicability to God presumes that both descriptions fix the same kind of service. -/
theorem two_names_for_service_ascribed_to_god_in_a_gloss_do_not_by_themselves_erase_a_distinction_among_recipient_relations
    {V P : Type}
    (appliedAt : V → P → Prop)
    (dulia latria : V)
    (god : P)
    (lordship : appliedAt dulia god)
    (creation : appliedAt latria god)
    (identityAssumed : ∀ a b p, appliedAt a p → appliedAt b p → a = b) :
    dulia = latria := identityAssumed dulia latria god lordship creation

/-- II-II.103.3, arg. 2. The objection applies the unity of charity to the service owed God and a human neighbor. Its inference requires transferring the unity of the reason for loving to the reason for serving. -/
theorem the_analogy_with_one_charity_for_god_and_neighbor_needs_the_same_ground_for_each_act_of_honor
    {R : Type}
    (loveGround serviceGround : R → R → Prop)
    (god neighbor : R)
    (charity : loveGround god neighbor)
    (analogy : ∀ p q, loveGround p q → serviceGround p q) :
    serviceGround god neighbor := analogy god neighbor charity

/-- II-II.103.3, arg. 3. The objection uses Wisdom 2 on human beings as images of God. Inferring that every human honor is prototype-directed requires treating every reference to an image as an act toward it precisely as an image. -/
theorem the_image_objection_depends_on_every_honor_to_a_person_being_intended_as_honor_to_the_divine_prototype
    {A : Type}
    (honorsPerson regardsAsImage directedToPrototype : A → Prop)
    (imagePremise : ∀ a, honorsPerson a → regardsAsImage a)
    (reference : ∀ a, regardsAsImage a → directedToPrototype a) :
    ∀ a, honorsPerson a → directedToPrototype a := fun a h => reference a (imagePremise a h)

/-- II-II.103.3, s. c.. The contrary cites Augustine’s account of two uses of service. In his interpretation, service due to a human master provides a case of dulia outside the service restricted to God. -/
theorem augustines_latin_and_greek_distinction_separates_human_service_from_the_worship_of_god
    {A : Type}
    (humanDulia divineLatria : A → Prop)
    (instanceOfService : A)
    (human : humanDulia instanceOfService)
    (divineScope : ¬ divineLatria instanceOfService) :
    ¬ (∀ a, humanDulia a → divineLatria a) := fun h => divineScope (h instanceOfService human)

/-- II-II.103.3, ad 1. The reply distinguishes what creatures share by participation from creation, which it treats as proper to God. A creature with limited lordship supplies a counterexample to the identity of the two grounds. -/
theorem the_gloss_can_name_gods_lordship_by_preeminence_without_ascribing_creative_power_to_a_creature
    {P : Type}
    (hasLordship creativePower : P → Prop)
    (creature : P)
    (participated : hasLordship creature)
    (incommunicable : ¬ creativePower creature) :
    ¬ (∀ p, hasLordship p → creativePower p) := fun h => incommunicable (h creature participated)

/-- II-II.103.3, ad 2. Aquinas says that charity loves the neighbor for God’s sake, whereas the grounds of human and divine service differ. The relation unifying love is consequently insufficient to identify the two kinds of service. -/
theorem one_formal_reason_for_charity_toward_god_and_neighbor_does_not_imply_one_formal_reason_for_all_service
    {P G : Type}
    (groundOfCharity groundOfService : P → G)
    (god neighbor : P)
    (charity : groundOfCharity god = groundOfCharity neighbor)
    (service : groundOfService god ≠ groundOfService neighbor) :
    ¬ (∀ p q, groundOfCharity p = groundOfCharity q → groundOfService p = groundOfService q) := fun h => service (h god neighbor charity)

/-- II-II.103.3, ad 3. Aquinas distinguishes treating an image precisely as image from honoring a person for that person’s own dignity. The first movement refers to the prototype, yet the general description of human honor does not entail an actual intention directed to the prototype. -/
theorem honoring_an_image_as_an_image_and_honoring_a_person_for_personal_dignity_can_have_different_references
    {A : Type}
    (honorsHuman treatedAsImage refersToPrototype : A → Prop)
    (recognition : A)
    (humanDignity : honorsHuman recognition)
    (personalAim : ¬ refersToPrototype recognition)
    (relativeHonor : ∀ a, treatedAsImage a → refersToPrototype a) :
    (¬ treatedAsImage recognition) ∧ ¬ (∀ a, honorsHuman a → refersToPrototype a) := ⟨fun h => personalAim (relativeHonor recognition h), fun h => personalAim (h recognition humanDignity)⟩

/-- II-II.103.4, arg. 1. The objector points to different reasons for honoring three human roles. Under the premise that the classification follows the formal object, the distinct grounds can differentiate species within the broad use of dulia. -/
theorem the_king_parent_and_teacher_examples_differentiate_broad_human_reverence_by_its_ground
    {A G K : Type}
    (ground : A → G)
    (kind : A → K)
    (filial pedagogical : A)
    (different : ground filial ≠ ground pedagogical)
    (specification : ∀ a b, kind a = kind b → ground a = ground b) :
    kind filial ≠ kind pedagogical := fun h => different (specification filial pedagogical h)

/-- II-II.103.4, arg. 2. The objector compares hyperdulia to an intermediate color. Its inference from an intermediate rank to a distinct species requires the premise that a difference in rank suffices to specify a new kind. -/
theorem treating_hyperdulia_as_a_middle_species_requires_more_than_its_preeminent_degree
    {A : Type}
    (differsInRank differsInKind : A → A → Prop)
    (ordinary preeminent : A)
    (rank : differsInRank ordinary preeminent)
    (analogy : ∀ a b, differsInRank a b → differsInKind a b) :
    differsInKind ordinary preeminent := analogy ordinary preeminent rank

/-- II-II.103.4, arg. 3. The objection contrasts the image of God in a person with a trace in another creature and cites the cross. Counting these as different forms of dulia requires assigning the material object a title as an independent recipient. -/
theorem the_objection_from_image_and_trace_requires_intrinsic_honor_for_the_irrational_object
    {A : Type}
    (outwardlyRevered intrinsicTitle : A → Prop)
    (cross : A)
    (gesture : outwardlyRevered cross)
    (supposedGeneral : ∀ a, outwardlyRevered a → intrinsicTitle a) :
    intrinsicTitle cross := supposedGeneral cross gesture

/-- II-II.103.4, s. c.. The contrary argues from the two opposed classifications. Its inference to the lack of subdivisions in dulia needs the assumption that division of dulia would entail division of latria. -/
theorem the_inference_from_undivided_latria_to_undivided_dulia_presupposes_corresponding_internal_divisions
    {V : Type}
    (subdivides : V → Prop)
    (latria dulia : V)
    (single : ¬ subdivides latria)
    (analogy : subdivides dulia → subdivides latria) :
    ¬ subdivides dulia := fun h => single (analogy h)

/-- II-II.103.4, ad 1. The reply confines the first objection to the common use. A pupil’s act of honor is an instance of broad dulia outside service under the specific master-servant relation. -/
theorem the_case_of_honor_to_a_teacher_belongs_to_the_broad_sense_of_dulia_without_exhausting_the_strict_one
    {A : Type}
    (broadDulia strictDulia honorsTeacher : A → Prop)
    (act : A)
    (teaching : honorsTeacher act)
    (wider : ∀ a, honorsTeacher a → broadDulia a)
    (narrower : ¬ strictDulia act) :
    ¬ (∀ a, broadDulia a → strictDulia a) := Aquinas.HonorAndService.broad_human_reverence_extends_beyond_the_strict_use_of_dulia broadDulia strictDulia honorsTeacher act teaching wider narrower

/-- II-II.103.4, ad 2. The reply treats hyperdulia as the preeminent species of broadly understood human reverence. The Third Part’s discussion of Mary supplies the corresponding example of divine maternity and the distinct boundary for latria. -/
theorem marys_relation_to_god_can_ground_preeminent_human_reverence_while_latria_remains_reserved_to_god
    {P : Type}
    (mary : P)
    (divine latria mother hyperdulia : P → Prop)
    (creature : ¬ divine mary)
    (worship : ∀ p, latria p → divine p)
    (maternity : mother mary)
    (excellence : ∀ p, mother p → hyperdulia p) :
    hyperdulia mary ∧ ¬ latria mary := Aquinas.WorshipAndMediation.preeminent_honour_for_mary_preserves_the_limit_of_latria mary divine latria mother hyperdulia creature worship maternity excellence

/-- II-II.103.4, ad 3. Aquinas compares the cross with royal purple in John Damascene’s analogy. The previously proved account of relative honor gives the representational case. It distinguishes honor reaching Christ through an image from an independent intrinsic title of the material. -/
theorem honoring_the_cross_referentially_does_not_supply_its_material_with_an_intrinsic_title_to_divine_worship
    {I P : Type}
    (image : I)
    (christ : P)
    (represents : I → P)
    (latria : P → Prop)
    (relative intrinsic : I → Prop)
    (likeness : represents image = christ)
    (honour : latria christ)
    (reference : ∀ i, relative i ↔ latria (represents i))
    (material : ¬ intrinsic image) :
    relative image ∧ ¬ intrinsic image := Aquinas.VisibleSignsAndThePrototypeOfReligiousHonorDisputed.the_image_of_christ_receives_relative_honor_by_reference_to_the_person_it_represents image christ represents latria relative intrinsic likeness honour reference material

end Aquinas.DivineWorshipHumanReverenceAndTheReferenceOfAnImageDisputed
