import Scholasticism.Aquinas.TimeOfASignAndProportionToTheEndOfWorshipDisputed
import Scholasticism.Aquinas.IdolatryAndHonor
import Scholasticism.Aquinas.WorshipAndMediation

namespace Aquinas.VisibleSignsAndThePrototypeOfReligiousHonorDisputed

/-- II-II.94.1, arg. 1. The objection compares the unbelief attributed to two agents. A common feature of the agent cannot alone prove that an interior assent and an exterior act of worship belong to the same immediate moral kind. -/
theorem a_difference_between_unbelief_and_its_outward_profession_prevents_transfer_of_every_classification
    {A : Type}
    (manifestsUnbelief strictlyOpinion outwardCult : A → Prop)
    (ritual : A)
    (professes : manifestsUnbelief ritual)
    (externalAct : outwardCult ritual)
    (distinction : ∀ a, outwardCult a → ¬ strictlyOpinion a) :
    ∃ a, manifestsUnbelief a ∧ ¬ strictlyOpinion a := ⟨ritual, professes, distinction ritual externalAct⟩

/-- II-II.94.1, arg. 2. The objector compares the pursuit of real or apparent happiness with worship of the true God or of another recipient. Sharing the genus of an act does not imply equal success in attaining its normative end. -/
theorem a_single_name_for_the_act_of_worship_does_not_yet_classify_it_as_an_act_of_virtue
    {A : Type}
    (performsCult properlyDirected : A → Prop)
    (misdirected : A)
    (act : performsCult misdirected)
    (objectDefect : ¬ properlyDirected misdirected) :
    ¬ (∀ a, performsCult a → properlyDirected a) := fun h => objectDefect (h misdirected act)

/-- II-II.94.1, arg. 3. First Corinthians 8 and 10 are invoked against treating idolatry as a species at all. Denying divinity to a material figure leaves open that someone actually performs worship before it. -/
theorem the_inference_from_an_idols_nothingness_to_no_action_requires_an_equivocation_about_what_exists
    {P : Type}
    (receivesAnActOfCult possessesDivinity : P → Prop)
    (imageObject : P)
    (act : receivesAnActOfCult imageObject)
    (paulineReading : ¬ possessesDivinity imageObject) :
    ∃ p, receivesAnActOfCult p ∧ ¬ possessesDivinity p := ⟨imageObject, act, paulineReading⟩

/-- II-II.94.1, arg. 4. The objection invokes Romans 1. Directing divine honor to a creature without an image tests a proposed definition that would require an image in every case. -/
theorem divine_honor_given_to_a_creature_does_not_require_the_presence_of_a_material_image
    {A : Type}
    (worshipsCreature usesImage : A → Prop)
    (directWorship : A)
    (recipient : worshipsCreature directWorship)
    (noRepresentation : ¬ usesImage directWorship) :
    ¬ (∀ a, worshipsCreature a → usesImage a) := fun h => noRepresentation (h directWorship recipient)

/-- II-II.94.1, s. c.. The contrary takes Acts 17 as applying idolatry and superstition to conduct in Athens. The shared example establishes overlap; a universal classification also calls for the rule of the respondeo. -/
theorem pauls_description_of_athens_supports_a_common_instance_of_the_two_terms_in_acts
    {A : Type}
    (idolatrous superstitious : A → Prop)
    (athenianPractice : A)
    (observation : idolatrous athenianPractice)
    (paulineDescription : superstitious athenianPractice) :
    ∃ a, idolatrous a ∧ superstitious a := ⟨athenianPractice, observation, paulineDescription⟩

/-- II-II.94.1, ad 1. Aquinas classifies the outward cult under superstition and the false opinion under unbelief. Interpreting the first as a profession of the second preserves their difference in immediate act. -/
theorem an_exterior_profession_of_unbelief_and_an_interior_false_opinion_can_have_distinct_moral_descriptions
    {A : Type}
    (outwardProfession falseOpinion : A → Prop)
    (performance assent : A)
    (expressed : outwardProfession performance)
    (unlike : ¬ falseOpinion performance)
    (held : falseOpinion assent) :
    (∃ a, outwardProfession a ∧ ¬ falseOpinion a) ∧ performance ≠ assent := ⟨⟨performance, expressed, unlike⟩, fun e => unlike (e ▸ held)⟩

/-- II-II.94.1, ad 2. Aquinas’s analogy distinguishes the material action of paying tribute from its normative specification by the recipient. The latter can fail while the former is present. -/
theorem tribute_to_a_pretender_can_be_a_payment_without_being_a_payment_to_the_right_ruler
    {P : Type}
    (receivedTribute entitledToTribute : P → Prop)
    (pretender : P)
    (payment : receivedTribute pretender)
    (noTitle : ¬ entitledToTribute pretender) :
    ¬ (∀ p, receivedTribute p → entitledToTribute p) := fun h => noTitle (h pretender payment)

/-- II-II.94.1, ad 3. Aquinas reads Paul’s nothing as denying an alleged living or divine power, and also denies the changes of status attributed to the offered food. The figure’s physical existence does not imply the power being denied. -/
theorem the_denial_of_divine_power_in_the_figure_is_compatible_with_its_material_existence
    {P : Type}
    (materiallyExists bearsDivinePower : P → Prop)
    (figure : P)
    (visible : materiallyExists figure)
    (interpretation : ¬ bearsDivinePower figure) :
    ¬ (∀ p, materiallyExists p → bearsDivinePower p) := fun h => interpretation (h figure visible)

/-- II-II.94.1, ad 4. The reply distinguishes the custom from which the name was taken from what it came to signify, applying the earlier distinction between word origin and extension to cases of creature worship. -/
theorem a_name_drawn_from_habitual_use_of_an_image_can_extend_to_worship_without_one
    {A : Type}
    (creatureCult calledIdolatry usesVisibleImage : A → Prop)
    (directCult : A)
    (creature : creatureCult directCult)
    (direct : ¬ usesVisibleImage directCult)
    (extension : ∀ a, creatureCult a → calledIdolatry a) :
    ∃ a, calledIdolatry a ∧ ¬ usesVisibleImage a := ⟨directCult, extension directCult creature, direct⟩

/-- II-II.94.2, arg. 1. The objector cites Exodus 25 and church practice. The presence of an authorized image is insufficient for the further claim that divine honor belongs to that image considered in itself. -/
theorem the_cherubim_in_exodus_establish_the_use_of_images_without_specifying_them_as_the_recipients_of_divine_worship
    {I : Type}
    (authorizedImage intrinsicallyDueLatria : I → Prop)
    (cherub : I)
    (exodus : authorizedImage cherub)
    (signOnly : ¬ intrinsicallyDueLatria cherub) :
    ¬ (∀ i, authorizedImage i → intrinsicallyDueLatria i) := fun h => signOnly (h cherub exodus)

/-- II-II.94.2, arg. 2. The objector adduces angels and saints as superior. The earlier unique-recipient argument excludes a transfer from that premise to a claim on divine worship. -/
theorem the_premise_that_superiors_deserve_reverence_leaves_the_kind_of_reverence_undetermined
    {P : Type}
    (superior dueLatria : P → Prop)
    (saint god : P)
    (rank : superior saint)
    (created : saint ≠ god)
    (principle : ∀ p, dueLatria p → p = god) :
    ¬ (∀ p, superior p → dueLatria p) := Aquinas.IdolatryAndHonor.superiority_over_someone_does_not_establish_a_claim_to_divine_worship superior dueLatria saint god rank created principle

/-- II-II.94.2, arg. 3. The objector distinguishes the agent’s faith from external conduct. If the conduct signifies a contrary profession, inward assent and a false sign can both be present. -/
theorem the_objection_from_interior_faith_needs_the_outward_act_to_be_morally_indifferent_as_a_sign
    {A : Type}
    (retainsInwardFaith enactsContrarySign : A → Prop)
    (dissemblingAct : A)
    (belief : retainsInwardFaith dissemblingAct)
    (outward : enactsContrarySign dissemblingAct) :
    ¬ (∀ a, retainsInwardFaith a → ¬ enactsContrarySign a) := fun h => h dissemblingAct belief outward

/-- II-II.94.2, s. c.. The contrary interprets the two expressions in Exodus 20 as addressing outward adoration and inward cult. On that gloss avoiding either one alone cannot warrant the other. -/
theorem the_gloss_on_exodus_distinguishes_an_outward_and_an_inward_object_of_the_prohibition
    {A : Type}
    (outwardAdoration inwardCult forbidden : A → Prop)
    (first : ∀ a, outwardAdoration a → forbidden a)
    (second : ∀ a, inwardCult a → forbidden a) :
    ∀ a, outwardAdoration a ∨ inwardCult a → forbidden a := fun a h => h.elim (first a) (second a)

/-- II-II.94.2, ad 1. Aquinas explicitly refers the reader forward to the Tertia Pars. Its theorem gives the relative honor of Christ’s image through its prototype while excluding intrinsic honor for the material image. -/
theorem the_image_of_christ_receives_relative_honor_by_reference_to_the_person_it_represents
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
    relative image ∧ ¬ intrinsic image := Aquinas.WorshipAndMediation.relative_honour_of_an_image_follows_its_prototype image christ represents latria relative intrinsic likeness honour reference material

end Aquinas.VisibleSignsAndThePrototypeOfReligiousHonorDisputed
