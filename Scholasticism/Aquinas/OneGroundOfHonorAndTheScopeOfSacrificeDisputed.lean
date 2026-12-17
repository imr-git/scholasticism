import Scholasticism.Aquinas.DirectWorshipAndCommandedMercyDisputed
import Scholasticism.Aquinas.ReligionAsVirtue

namespace Aquinas.OneGroundOfHonorAndTheScopeOfSacrificeDisputed

/-- II-II.81.3, arg. 1. The objection adduces the three persons and the attributes. Its proposed individuation requires a difference in the aspect under which worship honors them. -/
theorem a_plurality_of_attributes_yields_distinct_virtues_only_if_it_distinguishes_the_formal_object
    {A R K : Type}
    (formalAspect : A → R)
    (virtueKind : A → K)
    (consideredOne consideredTwo : A)
    (difference : formalAspect consideredOne ≠ formalAspect consideredTwo)
    (specification : ∀ a b, virtueKind a = virtueKind b → formalAspect a = formalAspect b) :
    virtueKind consideredOne ≠ virtueKind consideredTwo := fun h => difference (specification consideredOne consideredTwo h)

/-- II-II.81.3, arg. 2. The objector adduces prayer, vow and sacrifice. Two distinct examples suffice to refute the reading of one act per virtue as numerical uniqueness. -/
theorem prayer_and_vow_are_distinct_acts_named_within_the_same_list_of_religious_works
    {A : Type}
    (religiousWork : A → Prop)
    (prayer vow : A)
    (prays : religiousWork prayer)
    (promises : religiousWork vow)
    (difference : prayer ≠ vow) :
    ¬ (∀ a b, religiousWork a → religiousWork b → a = b) := fun h => difference (h prayer vow prays promises)

/-- II-II.81.3, arg. 3. The objection argues for distinct virtues from distinct grounds of adoration. A distinction of material objects alone would not establish its premise about the ground. -/
theorem the_objection_about_an_image_requires_the_ground_of_adoration_to_end_at_the_material_representation
    {A R K : Type}
    (reasonOfAdoration : A → R)
    (virtueKind : A → K)
    (beforeImage directAdoration : A)
    (allegedReasons : reasonOfAdoration beforeImage ≠ reasonOfAdoration directAdoration)
    (specification : ∀ a b, virtueKind a = virtueKind b → reasonOfAdoration a = reasonOfAdoration b) :
    virtueKind beforeImage ≠ virtueKind directAdoration := fun h => allegedReasons (specification beforeImage directAdoration h)

/-- II-II.81.3, s. c.. The contrary invokes one God and one faith. The professed object is common to two instances of the true religion in the cited argument. -/
theorem the_profession_in_ephesians_refers_two_genuine_acts_of_worship_to_the_same_god
    {A G : Type}
    (professedGod : A → G)
    (trueAct : A → Prop)
    (firstAct secondAct : A)
    (god : G)
    (first : trueAct firstAct)
    (second : trueAct secondAct)
    (unity : ∀ a, trueAct a → professedGod a = god) :
    professedGod firstAct = professedGod secondAct := (unity firstAct first).trans (unity secondAct second).symm

/-- II-II.81.3, ad 1. Aquinas holds that the three persons constitute one principle of creation and governance. Applying the article’s formal-ground theorem gives one kind of worship for the two works considered. -/
theorem the_single_principle_of_creation_and_governance_specifies_one_worship_in_the_reply_on_the_trinity
    {A R K : Type}
    (formalReason : A → R)
    (kindOfWorship : A → K)
    (forCreation forGovernance : A)
    (onePrinciple : formalReason forCreation = formalReason forGovernance)
    (specification : ∀ a b, formalReason a = formalReason b → kindOfWorship a = kindOfWorship b) :
    kindOfWorship forCreation = kindOfWorship forGovernance := Aquinas.ReligionAsVirtue.creation_and_governance_share_one_formal_ground_of_reverence formalReason kindOfWorship forCreation forGovernance onePrinciple specification

/-- II-II.81.3, ad 2. Worship names the divine excellence acknowledged. Service names the worshipper’s corresponding subjection. One religious act can express both relations. -/
theorem the_same_profession_of_excellence_and_subjection_can_be_described_as_worship_and_service
    {A : Type}
    (acknowledgesExcellence expressesSubjection worship service : A → Prop)
    (act : A)
    (honor : acknowledgesExcellence act)
    (submission : expressesSubjection act)
    (cult : ∀ a, acknowledgesExcellence a → worship a)
    (labor : ∀ a, expressesSubjection a → service a) :
    ∃ a, worship a ∧ service a := ⟨act, cult act honor, labor act submission⟩

/-- II-II.81.3, ad 3. The reply concerns the image specifically as representation. Applying its reference to Christ identifies the terminus with that of direct adoration. -/
theorem when_an_image_is_regarded_as_an_image_the_terminus_of_its_veneration_is_the_one_represented
    {I P : Type}
    (represented veneratedThrough : I → P)
    (imageOfChrist : I)
    (christ : P)
    (portrait : represented imageOfChrist = christ)
    (reference : ∀ i, veneratedThrough i = represented i) :
    veneratedThrough imageOfChrist = christ := (reference imageOfChrist).trans portrait

/-- II-II.81.4, arg. 1. The objection combines Augustine’s definition of true sacrifice with its inclusion in religion. The resulting extension follows when all works under discussion aim at holy communion. -/
theorem augustines_broad_sense_of_sacrifice_covers_works_ordered_to_communion_with_god
    {A : Type}
    (virtuous directedToCommunion trueSacrifice belongsToReligion : A → Prop)
    (direction : ∀ a, virtuous a → directedToCommunion a)
    (augustine : ∀ a, directedToCommunion a → trueSacrifice a)
    (inclusion : ∀ a, trueSacrifice a → belongsToReligion a) :
    ∀ a, virtuous a → belongsToReligion a := fun a h => inclusion a (augustine a (direction a h))

/-- II-II.81.4, arg. 2. The objector cites 1 Corinthians 10. On the premise that this direction to glory gives a work a relation to religion, the scope of that relation follows the precept. -/
theorem the_pauline_precept_can_extend_divine_glory_as_an_end_to_the_ordinary_works_it_covers
    {A : Type}
    (underPrecept directedToGlory relatedToReligion : A → Prop)
    (paul : ∀ a, underPrecept a → directedToGlory a)
    (inference : ∀ a, directedToGlory a → relatedToReligion a) :
    ∀ a, underPrecept a → relatedToReligion a := fun a h => inference a (paul a h)

/-- II-II.81.4, arg. 3. The objection compares one charity toward God and neighbor with their respective honors. Carrying unity across the analogy requires a further implication connecting the two classifications. -/
theorem the_analogy_between_honor_and_love_requires_an_additional_principle_of_individuation
    {P L H : Type}
    (loveKind : P → L)
    (honorKind : P → H)
    (god neighbor : P)
    (charity : loveKind god = loveKind neighbor)
    (proposedAnalogy : ∀ p q, loveKind p = loveKind q → honorKind p = honorKind q) :
    honorKind god = honorKind neighbor := proposedAnalogy god neighbor charity

/-- II-II.81.4, s. c.. The contrary appeals to the division of justice. Two terms assigned different places in that division cannot be numerically the same term. -/
theorem the_list_of_parts_of_justice_assigns_religion_a_place_distinct_from_another_part
    {V K : Type}
    (placeInDivision : V → K)
    (religion piety : V)
    (classification : placeInDivision religion ≠ placeInDivision piety) :
    religion ≠ piety := fun h => classification (congrArg placeInDivision h)

/-- II-II.81.4, ad 1. Aquinas accepts Augustine’s broad description by reference to the end. An act can fall under this description without being immediately elicited by religion. -/
theorem the_work_called_sacrifice_by_dedication_can_retain_the_immediate_object_of_another_virtue
    {A : Type}
    (directedToReverence broadSacrifice elicitedByReligion : A → Prop)
    (workOfMercy : A)
    (dedication : directedToReverence workOfMercy)
    (augustine : ∀ a, directedToReverence a → broadSacrifice a)
    (mercy : ¬ elicitedByReligion workOfMercy) :
    ∃ a, broadSacrifice a ∧ ¬ elicitedByReligion a := ⟨workOfMercy, augustine workOfMercy dedication, mercy⟩

/-- II-II.81.4, ad 2. Aquinas distinguishes the range of religion’s commands from its own specific work. A work for divine glory with another immediate object distinguishes the ranges. -/
theorem a_command_reaching_every_dedicated_act_does_not_make_religion_elicit_every_such_act
    {A : Type}
    (directedToGlory commandedByReligion elicitedByReligion : A → Prop)
    (work : A)
    (dedication : directedToGlory work)
    (commandScope : ∀ a, directedToGlory a → commandedByReligion a)
    (otherObject : ¬ elicitedByReligion work) :
    ¬ (∀ a, commandedByReligion a → elicitedByReligion a) := fun h => otherObject (h work (commandScope work dedication))

/-- II-II.81.4, ad 3. The reply distinguishes goodness as the object of love from excellence as the ground of honor. The same communicated good can coexist with distinct grounds of honor. -/
theorem creaturely_participation_in_goodness_does_not_communicate_the_divine_excellence_that_specifies_honor
    {P G E : Type}
    (goodLoved : P → G)
    (excellenceHonored : P → E)
    (god creature : P)
    (participation : goodLoved god = goodLoved creature)
    (transcendence : excellenceHonored god ≠ excellenceHonored creature) :
    ¬ (∀ p q, goodLoved p = goodLoved q → excellenceHonored p = excellenceHonored q) := fun h => transcendence (h god creature participation)

end Aquinas.OneGroundOfHonorAndTheScopeOfSacrificeDisputed
