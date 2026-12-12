import Scholasticism.Aquinas.MoralSinSpecies
import Scholasticism.Aquinas.OmissionVoluntaryControlAndTheTwoRulesOfAction

namespace Aquinas.TheFormalObjectOfFaultAndGregorysDivisionOfVices

/-- I-II.72.1, arg. 1. The objection invokes the final cause as the primary measure of moral goodness or badness and contrasts it with the object. -/
theorem an_ordering_by_ends_can_undermine_classification_by_objects_only_if_the_two_classifications_differ
    {A K : Type}
    (wrong : A)
    (byEnd byObject actualKind : A → K)
    (rule : actualKind wrong = byEnd wrong)
    (presumedDifference : byEnd wrong ≠ byObject wrong) :
    actualKind wrong ≠ byObject wrong := fun h => presumedDifference (rule.symm.trans h)

/-- I-II.72.1, ad 1. The will as the first voluntary principle has an end under the aspect of a good intended. The two classifications then factor through one object. -/
theorem the_end_sought_by_the_will_can_be_its_object_and_thus_give_one_classification_under_both_descriptions
    {A O K : Type}
    (act : A)
    (endOf objectOf : A → O)
    (kind : O → K)
    (will : ∀ a, objectOf a = endOf a) :
    kind (objectOf act) = kind (endOf act) := congrArg kind (will act)

/-- I-II.72.1, arg. 2. The objection begins with a principle about privations and treats the entire fault as one. -/
theorem the_rule_for_specifying_a_privation_by_its_opposite_applies_to_fault_only_under_the_pure_privation_description
    {A : Type}
    (fault : A)
    (purePrivation namedByOpposite : A → Prop)
    (presumed : purePrivation fault)
    (rule : ∀ a, purePrivation a → namedByOpposite a) :
    namedByOpposite fault := rule fault presumed

/-- I-II.72.1, ad 2. The disorder belongs to an actual voluntary deed. Even an opposing virtue traces its distinction to an object. -/
theorem classification_by_opposed_virtues_and_by_objects_can_agree_because_the_virtues_are_themselves_distinguished_by_objects
    {A V O : Type}
    (x y : A)
    (opposingVirtue : A → V)
    (objectOf : A → O)
    (virtueObject : V → O)
    (correspondence : ∀ a, objectOf a = virtueObject (opposingVirtue a))
    (difference : objectOf x ≠ objectOf y) :
    opposingVirtue x ≠ opposingVirtue y := fun eq => difference ((correspondence x).trans ((congrArg virtueObject eq).trans (correspondence y).symm))

/-- I-II.72.1, arg. 3. The objection uses Gregory on pride about different kinds of objects and the multiplicity of goods desired by avarice. -/
theorem a_material_object_test_would_separate_pride_in_spiritual_and_bodily_goods_even_when_the_formal_aim_is_shared
    {A O K : Type}
    (bodily spiritual : A)
    (matter : A → O)
    (kind : A → K)
    (different : matter bodily ≠ matter spiritual)
    (bothPride : kind bodily = kind spiritual) :
    ¬ (∀ x y, kind x = kind y → matter x = matter y) := fun all => different (all bodily spiritual bothPride)

/-- I-II.72.1, ad 3. Pride concerns excellence under different material conditions, while avarice concerns an abundance of usable goods. A formal object can be invariant across the difference. -/
theorem diverse_material_objects_can_share_the_formal_aim_of_excellence_or_of_abundance_for_use
    {A M O K : Type}
    (spiritual bodily : A)
    (matter : A → M)
    (aim : A → O)
    (speciesOfAim : O → K)
    (different : matter spiritual ≠ matter bodily)
    (excellence : aim spiritual = aim bodily) :
    (matter spiritual ≠ matter bodily ∧ speciesOfAim (aim spiritual) = speciesOfAim (aim bodily)) ∧ ¬ (∀ x y, aim x = aim y → matter x = matter y) := ⟨⟨different,congrArg speciesOfAim excellence⟩,fun all => different (all spiritual bodily excellence)⟩

/-- I-II.72.1, s. c.. The counterauthority applies the preceding definition of sin to the fact that acts are specified by objects. -/
theorem the_difference_of_objects_carries_through_the_word_deed_or_desire_classification_of_fault
    {A O K : Type}
    (x y : A)
    (objectOf : A → O)
    (speciesOf : A → K)
    (objects : objectOf x ≠ objectOf y)
    (definitionOfKinds : ∀ a b, speciesOf a = speciesOf b → objectOf a = objectOf b) :
    speciesOf x ≠ speciesOf y := fun eq => objects (definitionOfKinds x y eq)

/-- I-II.72.1, co.. Dionysius supplies the premise that evil as such is not directly intended. A common privation of order therefore need not identify the positive objects chosen. -/
theorem one_shared_disorder_does_not_identify_the_species_of_two_acts_with_different_chosen_formal_objects
    {A O K : Type}
    (x y : A)
    (objectOf : A → O)
    (speciesOf : A → K)
    (disordered : A → Prop)
    (shared : disordered x ∧ disordered y)
    (objects : objectOf x ≠ objectOf y)
    (formal : ∀ a b, speciesOf a = speciesOf b → objectOf a = objectOf b) :
    (disordered x ∧ disordered y) ∧ speciesOf x ≠ speciesOf y := ⟨shared,Aquinas.MoralSinSpecies.the_chosen_object_distinguishes_sins_in_species objectOf speciesOf x y objects formal⟩

/-- I-II.72.2, arg. 1. The Pauline list exceeds sins completed in bodily pleasure. This evidence motivates the distinction of senses. -/
theorem taking_works_of_the_flesh_in_galatians_as_a_technical_definition_would_classify_even_idolatry_as_carnal
    {A : Type}
    (idolatry : A)
    (calledWorkOfFlesh technicallyCarnal : A → Prop)
    (list : calledWorkOfFlesh idolatry)
    (identification : ∀ a, calledWorkOfFlesh a → technicallyCarnal a) :
    technicallyCarnal idolatry := identification idolatry list

/-- I-II.72.2, ad 1. The gloss on Galatians and Augustine City XIV take flesh metonymically for a person living according to self. This can be true of seeking approval. -/
theorem flesh_as_the_whole_person_turned_toward_self_has_a_wider_extension_than_bodily_pleasure
    {A : Type}
    (vainglory : A)
    (accordingToSelf broadFlesh bodilyPleasure technicalCarnal : A → Prop)
    (exampleOfPraise : accordingToSelf vainglory ∧ ¬ bodilyPleasure vainglory)
    (metonym : ∀ a, accordingToSelf a → broadFlesh a)
    (strictClass : ∀ a, technicalCarnal a → bodilyPleasure a) :
    (broadFlesh vainglory ∧ ¬ technicalCarnal vainglory) ∧ ¬ (∀ a, broadFlesh a → technicalCarnal a) := by
  have b := metonym vainglory exampleOfPraise.1
  have n : ¬ technicalCarnal vainglory := fun h => exampleOfPraise.2 (strictClass vainglory h)
  exact ⟨⟨b,n⟩,fun all => n (all vainglory b)⟩

/-- I-II.72.2, arg. 2. The objection reads Romans 8:13 with the premise that every fault is such a life and equates it with carnal sin in the special sense. -/
theorem romans_language_of_living_according_to_flesh_yields_a_universal_carnal_class_only_under_the_wide_identification
    {A : Type}
    (fault broadFlesh technicalCarnal : A → Prop)
    (paulineReading : ∀ a, fault a → broadFlesh a)
    (transfer : ∀ a, broadFlesh a → technicalCarnal a) :
    ∀ a, fault a → technicalCarnal a := fun a h => transfer a (paulineReading a h)

/-- I-II.72.2, arg. 3. Ephesians 4:23 speaks of the spirit of the mind. The objection bases classification on the consenting faculty. -/
theorem classifying_from_the_rational_source_of_consent_would_make_every_consented_bodily_fault_spiritual
    {A : Type}
    (act : A)
    (carnal rationalConsent spiritual : A → Prop)
    (bodily : carnal act)
    (consent : ∀ a, carnal a → rationalConsent a)
    (classBySource : ∀ a, rationalConsent a → spiritual a) :
    carnal act ∧ spiritual act := ⟨bodily,classBySource act (consent act bodily)⟩

/-- I-II.72.2, ad 3. The answer classifies by the delight sought as end. It acknowledges rational consent in the same action. -/
theorem the_rational_source_of_consent_and_the_bodily_pleasure_that_completes_the_act_can_belong_to_one_case
    {A : Type}
    (act : A)
    (rationalConsent bodilyCompletion carnal : A → Prop)
    (twoRespects : rationalConsent act ∧ bodilyCompletion act)
    (endRule : ∀ a, bodilyCompletion a → carnal a) :
    (rationalConsent act ∧ carnal act) ∧ ¬ (∀ a, rationalConsent a → ¬ carnal a) := by
  have c := endRule act twoRespects.2
  exact ⟨⟨twoRespects.1,c⟩,fun all => all act twoRespects.1 c⟩

/-- I-II.72.2, arg. 4. First Corinthians 6:18 and Ephesians 5 supply the pressure between the two proposed readings. -/
theorem making_pauls_description_of_sin_against_ones_body_exhaust_the_carnal_class_would_exclude_the_separately_listed_case_of_avarice
    {A : Type}
    (fornication avarice : A)
    (againstOwnBody carnal : A → Prop)
    (distinct : avarice ≠ fornication)
    (listed : carnal avarice)
    (specific : ∀ a, againstOwnBody a → a = fornication) :
    ¬ (∀ a, carnal a → againstOwnBody a) := fun all => distinct (specific avarice (all avarice listed))

/-- I-II.72.2, ad 4. Aquinas offers two readings of avarice in the list: wrongful appropriation in adultery, or the corporeal nature of what is possessed. On the second reading a bodily object and a delight of the mind coincide. -/
theorem a_corporeal_possession_does_not_make_the_avaricious_persons_delight_a_pleasure_of_touch
    {A : Type}
    (accumulation : A)
    (corporealPossession mentalDelight delightOfTouch : A → Prop)
    (miser : corporealPossession accumulation ∧ mentalDelight accumulation)
    (limitingCase : ¬ delightOfTouch accumulation) :
    (corporealPossession accumulation ∧ mentalDelight accumulation) ∧ ¬ (∀ a, corporealPossession a → delightOfTouch a) := ⟨miser,fun all => limitingCase (all accumulation miser.1)⟩

inductive PrincipalVice where
  | vainglory | envy | anger | sadness | avarice | gluttony | lust
  deriving DecidableEq

def completedInBodilyPleasure : PrincipalVice → Bool
  | .gluttony | .lust => true
  | _ => false

/-- I-II.72.2, s. c.. Gregory names vainglory, envy, anger, sadness, avarice, gluttony and lust. The last two are the carnal pair; the other five comprise the spiritual group. -/
theorem gregorys_two_carnal_and_five_spiritual_principal_vices_form_an_exhaustive_partition_of_his_seven_named_kinds
    (v : PrincipalVice) :
    (completedInBodilyPleasure v = true ↔ v = .gluttony ∨ v = .lust) ∧ (completedInBodilyPleasure v = false ↔ v = .vainglory ∨ v = .envy ∨ v = .anger ∨ v = .sadness ∨ v = .avarice) := by cases v <;> decide

/-- I-II.72.2, co.. The measure is where the pleasure is completed. One can delight in human praise simply as apprehended; gluttony is completed in the pleasure of eating. -/
theorem praise_and_food_can_both_be_apprehended_while_only_the_latter_case_is_completed_in_bodily_delight
    {A : Type}
    (gluttony praise : A)
    (food bodily carnal apprehended : A → Prop)
    (foodCase : food gluttony ∧ apprehended gluttony)
    (bodilyEnd : ∀ a, food a → bodily a)
    (classify : ∀ a, bodily a → carnal a)
    (approval : apprehended praise ∧ ¬ bodily praise) :
    (apprehended gluttony ∧ carnal gluttony) ∧ ¬ (∀ a, apprehended a → bodily a) := ⟨⟨foodCase.2,Aquinas.MoralSinSpecies.bodily_delight_classifies_gluttony food bodily carnal gluttony foodCase.1 bodilyEnd classify⟩,fun all => approval.2 (all praise approval.1)⟩

end Aquinas.TheFormalObjectOfFaultAndGregorysDivisionOfVices
