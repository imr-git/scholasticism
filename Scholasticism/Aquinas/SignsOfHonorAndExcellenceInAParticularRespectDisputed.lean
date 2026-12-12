import Scholasticism.Aquinas.ObservanceTheOfficeholderAndTheGroundsOfPriorityDisputed
import Scholasticism.Aquinas.HonorAndService

namespace Aquinas.SignsOfHonorAndExcellenceInAParticularRespectDisputed

/-- II-II.103.1, arg. 1. The objection treats reverence as a spiritual act of fear. Its inference to an exclusively interior act of honor depends on assigning to the expression whatever belongs to its motive. -/
theorem the_first_argument_identifies_the_reverence_motivating_honor_with_its_expression
    {A : Type}
    (whollyInterior : A → Prop)
    (reverence expression : A)
    (motive : whollyInterior reverence)
    (transfer : whollyInterior reverence → whollyInterior expression) :
    whollyInterior expression := transfer motive

/-- II-II.103.1, arg. 2. The objector cites Aristotle calling honor a reward of virtue. Treating this as fully adequate recompense supplies the extra step in the argument against a bodily sign. -/
theorem the_objection_excludes_corporeal_honor_only_by_making_every_reward_greater_than_virtue
    {A : Type}
    (calledReward fullyAdequate bodily : A → Prop)
    (honor : A)
    (aristotle : calledReward honor)
    (adequacy : ∀ a, calledReward a → fullyAdequate a)
    (proposedRank : ∀ a, fullyAdequate a → ¬ bodily a) :
    ¬ bodily honor := proposedRank honor (adequacy honor aristotle)

/-- II-II.103.1, arg. 3. The objection knows that praise and glory are external, but uses the unproved generalization that every external testimony must be one or the other. An externally expressed token outside both would refute it. -/
theorem being_distinct_from_praise_and_glory_does_not_entail_being_interior
    {A : Type}
    (exterior praise glory : A → Prop)
    (gesture : A)
    (visible : exterior gesture)
    (neither : ¬ praise gesture ∧ ¬ glory gesture) :
    ¬ (∀ a, exterior a → praise a ∨ glory a) := fun h => (h gesture visible).elim neither.1 neither.2

/-- II-II.103.1, s. c.. Jerome interprets the passage in terms of alms or a gift. On either reading his interpretation supplies a bodily sign within the meaning of honor in this place. -/
theorem jeromes_reading_of_double_honor_in_first_timothy_supplies_a_material_instance_of_honor
    {A : Type}
    (bodily isHonor : A → Prop)
    (gift : A)
    (temporalGift : bodily gift)
    (jerome : isHonor gift) :
    ¬ (∀ a, isHonor a → ¬ bodily a) := fun h => h gift jerome temporalGift

/-- II-II.103.1, ad 1. Aquinas assigns different roles to reverence in different persons. The giver’s reverence prompts a sign, and the sign aims to elicit reverence in other observers. -/
theorem reverence_can_be_the_motive_of_the_givers_honor_and_the_effect_sought_from_other_observers
    {P A : Type}
    (reveres : P → Prop)
    (makesSign : P → A → Prop)
    (elicitsReverence : A → P → Prop)
    (giver observer : P)
    (sign : A)
    (motive : reveres giver)
    (expression : ∀ p, reveres p → makesSign p sign)
    (intendedEnd : elicitsReverence sign observer) :
    makesSign giver sign ∧ elicitsReverence sign observer := ⟨expression giver motive, intendedEnd⟩

/-- II-II.103.1, ad 2. The reply interprets honor as the highest bodily testimony available while denying its adequacy as a reward of virtue. Matthew 5’s lamp illustrates the aspect of manifestation. -/
theorem a_visible_sign_can_make_virtue_known_without_being_its_adequate_reward
    {A : Type}
    (manifestsVirtue fullyRepaysVirtue : A → Prop)
    (bodilyHonor : A)
    (sign : manifestsVirtue bodilyHonor)
    (inadequate : ¬ fullyRepaysVirtue bodilyHonor) :
    ¬ (∀ a, manifestsVirtue a → fullyRepaysVirtue a) := fun h => inadequate (h bodilyHonor sign)

/-- II-II.103.1, ad 3. Aquinas distinguishes the material signs from their formal object. Praise uses words and regards goodness toward an end, while honor can use a gesture and can concern excellence absolutely. Glory is an effect in the knowledge of many. -/
theorem wordless_honor_distinguishes_the_range_of_external_signs_from_the_range_of_verbal_praise
    {A : Type}
    (honor verbal praise : A → Prop)
    (gesture : A)
    (recognition : honor gesture)
    (wordless : ¬ verbal gesture)
    (speech : ∀ a, praise a → verbal a) :
    honor gesture ∧ ¬ praise gesture := ⟨recognition, fun h => wordless (speech gesture h)⟩

/-- II-II.103.2, arg. 1. The objection cites Matthew 11 on rank and Revelation on the refusal of John’s gesture. Moving from that refusal to exclusion of every fitting honor requires identification of the entire range with the refused kind. -/
theorem the_angels_refusal_in_revelation_would_exclude_every_honor_only_if_all_honor_were_of_the_refused_kind
    {H : Type}
    (acceptedHonor refusedKind : H → Prop)
    (restriction : ∀ h, refusedKind h → ¬ acceptedHonor h)
    (coverage : ∀ h, refusedKind h) :
    ∀ h, ¬ acceptedHonor h := fun h => restriction h (coverage h)

/-- II-II.103.2, arg. 2. The objection considers wicked superiors. If honor always attested personal virtue, such a person would be ineligible, but that conclusion needs the exclusive account of the ground of honor. -/
theorem an_officeholder_can_lack_personal_virtue_without_losing_the_office_that_is_the_relevant_object_of_honor
    {P : Type}
    (personallyVirtuous meritsHonor : P → Prop)
    (holder : P)
    (vice : ¬ personallyVirtuous holder)
    (exclusiveGround : ∀ p, meritsHonor p → personallyVirtuous p) :
    ¬ meritsHonor holder := fun h => vice (exclusiveGround holder h)

/-- II-II.103.2, arg. 3. The objector cites Romans 12 and 1 Peter 2 on mutual and universal honor. If a strict overall order had to run toward every recipient, a pair honoring each other would violate its asymmetry. -/
theorem reciprocal_honor_cannot_require_each_person_to_be_absolutely_superior_to_the_other
    {P : Type}
    (honors greater : P → P → Prop)
    (first second : P)
    (reciprocal : honors first second ∧ honors second first)
    (strictOrder : ∀ x y, greater x y → ¬ greater y x) :
    ¬ (∀ x y, honors x y → greater y x) := fun h => strictOrder first second (h second first reciprocal.2) (h first second reciprocal.1)

/-- II-II.103.2, arg. 4. The narratives in Tobit and Esther give royal recognition to private persons. On the premise of their lower official rank, the narrative furnishes a counterexample to an exclusively hierarchical account. -/
theorem royal_honor_given_to_mordecai_or_tobit_shows_that_the_recipient_need_not_outrank_the_king
    {P : Type}
    (receivesRoyalHonor outranksKing : P → Prop)
    (mordecai : P)
    (esther : receivesRoyalHonor mordecai)
    (rank : ¬ outranksKing mordecai) :
    ¬ (∀ p, receivesRoyalHonor p → outranksKing p) := fun h => rank (h mordecai esther)

/-- II-II.103.2, s. c.. The contrary cites Aristotle. The comparison is represented in a specified respect, leaving to the response the question whether excellence must be measured against the one who honors. -/
theorem aristotles_assignment_of_honor_to_the_best_relies_on_a_dimension_of_excellence
    {P R : Type}
    (bestIn : P → R → Prop)
    (meritsHonor : P → Prop)
    (person : P)
    (respect : R)
    (best : bestIn person respect)
    (aristotle : ∀ p r, bestIn p r → meritsHonor p) :
    meritsHonor person := aristotle person respect best

/-- II-II.103.2, ad 1. Aquinas offers two readings. The angel may decline latria specifically, or may decline the honor that would imply superiority over John in the hoped-for glory. The first limits the type refused, the second its rationale. -/
theorem declining_divine_worship_leaves_open_other_kinds_of_honor_in_the_angels_reply
    {H : Type}
    (refused : H → Prop)
    (divineWorship otherHonor : H)
    (latria : refused divineWorship)
    (lesserAllowed : ¬ refused otherHonor) :
    refused divineWorship ∧ ¬ (∀ h, refused h) := ⟨latria, fun all => lesserAllowed (all otherHonor)⟩

/-- II-II.103.2, ad 2. The reply assigns recognition to dignity and to the community represented by the office. The disjunction between these grounds and personal virtue answers the objection in the case of a bad officeholder. -/
theorem recognition_of_a_corrupt_officeholders_station_need_not_attest_the_holders_personal_virtue
    {P : Type}
    (publicStanding personallyVirtuous owedOfficeHonor : P → Prop)
    (official : P)
    (office : publicStanding official)
    (vice : ¬ personallyVirtuous official)
    (recognition : ∀ p, publicStanding p → owedOfficeHonor p) :
    owedOfficeHonor official ∧ ¬ personallyVirtuous official := ⟨recognition official office, vice⟩

/-- II-II.103.2, ad 3. Aquinas reads the exhortation to humility through a respect in which another can be esteemed superior. The respects need not coincide, so opposed strict comparisons do not follow. -/
theorem mutual_deference_in_philippians_can_concern_different_respects_for_the_two_people
    {P R : Type}
    (excels : P → P → R → Prop)
    (first second : P)
    (wisdom generosity : R)
    (one : excels first second wisdom)
    (other : excels second first generosity)
    (strictInEach : ∀ p q r, excels p q r → ¬ excels q p r) :
    wisdom ≠ generosity := fun h => strictInEach first second generosity (h ▸ one) other

/-- II-II.103.2, ad 4. Aquinas interprets the examples of Tobit and Mordecai through virtue rather than royal dignity. Applying the response’s distinction yields a counterexample to overall superior standing as a condition of honor. -/
theorem a_private_person_honored_by_a_king_can_excel_in_one_respect_without_superior_station
    {P : Type}
    (excelsInOneRespect meritsHonor superiorOverall : P → Prop)
    (subject : P)
    (localExcellence : excelsInOneRespect subject)
    (ground : ∀ p, excelsInOneRespect p → meritsHonor p)
    (rank : ¬ superiorOverall subject) :
    ¬ (∀ p, meritsHonor p → superiorOverall p) := Aquinas.HonorAndService.honor_for_a_particular_excellence_need_not_imply_superiority_in_every_respect excelsInOneRespect meritsHonor superiorOverall subject localExcellence ground rank

end Aquinas.SignsOfHonorAndExcellenceInAParticularRespectDisputed
