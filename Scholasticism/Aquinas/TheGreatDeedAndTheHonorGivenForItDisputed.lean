import Scholasticism.Aquinas.DaringAfterCounselAndTheDirectOppositionOfAViceDisputed

namespace Aquinas.TheGreatDeedAndTheHonorGivenForItDisputed

/-- II-II.129.1, arg. 1. The objection treats the irascible and concupiscible powers as if their objects could never coincide under distinct descriptions. Its exclusion of honor from magnanimity rests on that exclusivity premise. -/
theorem the_objection_excludes_honor_only_if_what_is_desirable_cannot_also_be_considered_as_arduous
    {G : Type}
    (desirable arduous : G → Prop)
    (honor : G)
    (reward : desirable honor)
    (disjoint : ∀ g, desirable g → ¬ arduous g) :
    ¬ arduous honor := disjoint honor reward

/-- II-II.129.1, arg. 2. The objection compares virtue concerning actions with virtue concerning passions. Honor’s not being a passion would exclude it only if there could be no indirect relation of a virtue to the object of a passion. -/
theorem denying_that_honor_is_a_passion_excludes_it_only_if_every_object_related_to_the_virtue_must_itself_be_a_passion
    {G : Type}
    (passion concernsMagnanimity : G → Prop)
    (honor : G)
    (external : ¬ passion honor)
    (restriction : ∀ g, concernsMagnanimity g → passion g) :
    ¬ concernsMagnanimity honor := fun h => external (restriction honor h)

/-- II-II.129.1, arg. 3. The objector contrasts pursuit of great things with praiseworthy indifference to honors. Inferring from the latter to absence of magnanimity requires taking desire for public recognition as necessary to the pursuit of a worthy deed. -/
theorem the_objection_assumes_that_doing_what_is_worthy_of_honor_requires_desiring_the_external_recognition
    {P : Type}
    (pursuesGreatActs desiresRecognition : P → Prop)
    (person : P)
    (indifference : ¬ desiresRecognition person)
    (transfer : ∀ p, pursuesGreatActs p → desiresRecognition p) :
    ¬ pursuesGreatActs person := fun h => indifference (transfer person h)

/-- II-II.129.1, s. c.. The contrary cites Ethics IV on honors and dishonors. Aquinas distinguishes the matter of the virtue from striving for acts worthy of great honor. The worth of an unrecognized act is enough to refute identity of desert and reception. -/
theorem aristotles_assignment_of_honor_as_matter_preserves_the_distinction_between_deserving_and_receiving_it
    {A H : Type}
    (worthyOf receives : A → H → Prop)
    (deed : A)
    (honor : H)
    (desert : worthyOf deed honor)
    (unrecognized : ¬ receives deed honor) :
    ¬ (∀ a h, worthyOf a h → receives a h) := Aquinas.MagnanimityAndHonor.a_great_act_worthy_of_honor_and_honor_itself_play_different_roles worthyOf receives deed honor desert unrecognized

/-- II-II.129.1, ad 1. The reply adds difficulty to the formal aspect of honor relevant to magnanimity. The earlier account of hope makes the distinction testable on a contrast case, something readily desired which lacks the arduous character of the object of hope. -/
theorem the_arduous_aspect_of_a_desirable_good_distinguishes_the_object_of_hope_from_an_easy_good_simply_desired
    {G : Type}
    (desired hoped arduous futureGood possible : G → Prop)
    (easy : G)
    (division : ∀ g, hoped g → futureGood g ∧ arduous g ∧ possible g)
    (desire : desired easy)
    (facility : ¬ arduous easy) :
    desired easy ∧ ¬ hoped easy := Aquinas.MoralHope.hope_is_narrower_than_desire desired hoped arduous futureGood possible easy division desire facility

/-- II-II.129.1, ad 2. Aquinas expressly compares fortitude’s immediate regulation of fear with its mediated relation to danger. Magnanimity similarly regulates hope immediately and concerns honor as hope’s object. The inference preserves the two directions of relation. -/
theorem honor_can_be_the_indirect_matter_of_magnanimity_through_its_being_the_object_of_hope
    {V P G : Type}
    (regulates : V → P → Prop)
    (hasObject : P → G → Prop)
    (concernsIndirectly : V → G → Prop)
    (magnanimity : V)
    (hope : P)
    (honor : G)
    (immediate : regulates magnanimity hope)
    (object : hasObject hope honor)
    (throughPassion : ∀ v p g, regulates v p → hasObject p g → concernsIndirectly v g) :
    concernsIndirectly magnanimity honor := throughPassion magnanimity hope honor immediate object

/-- II-II.129.1, ad 3. The reply praises refusal to act unfittingly for honor and rejects an indifference that neglects genuinely worthy works. A common act may deserve recognition despite not receiving it or making its recognition the aim. -/
theorem indifference_to_applause_can_coexist_with_a_commitment_to_an_act_worthy_of_honor
    {A : Type}
    (worthyOfHonor aimedAtApplause : A → Prop)
    (deed : A)
    (worth : worthyOfHonor deed)
    (endOfDeed : ¬ aimedAtApplause deed) :
    ¬ (∀ a, worthyOfHonor a → aimedAtApplause a) := fun h => endOfDeed (h deed worth)

/-- II-II.129.2, arg. 1. The objector holds that magnitude is accidental to honor. The conclusion requires supposing that anything varying only in an accidental feature must belong to the same special moral matter. -/
theorem incidental_variation_in_honor_as_such_does_not_settle_the_difficulty_of_its_right_use
    {H : Type}
    (equallyHonors sameSpecialMatter : H → H → Prop)
    (great small : H)
    (commonDescription : equallyHonors great small)
    (unvarying : ∀ a b, equallyHonors a b → sameSpecialMatter a b) :
    sameSpecialMatter great small := unvarying great small commonDescription

/-- II-II.129.2, arg. 2. The objection compares meekness about anger with magnanimity about honor. Inferring from the breadth of the first to the breadth of the second depends on magnitude playing the same part in each kind of matter. -/
theorem the_parallel_with_meekness_requires_the_same_role_for_magnitude_in_two_different_kinds_of_matter
    {V : Type}
    (restrictedToGreat : V → Prop)
    (meekness magnanimity : V)
    (broad : ¬ restrictedToGreat meekness)
    (parity : restrictedToGreat magnanimity → restrictedToGreat meekness) :
    ¬ restrictedToGreat magnanimity := fun h => broad (parity h)

/-- II-II.129.2, arg. 3. The objector takes a modest honor to lie nearer to great honor than dishonor does. Inferring equal treatment from treatment of a more distant case presupposes closure under this nearness relation. -/
theorem an_objection_from_relative_nearness_requires_virtues_to_deal_with_every_intermediate_case_in_the_same_way
    {H : Type}
    (closer : H → H → Prop)
    (governed : H → Prop)
    (modest dishonor : H)
    (nearness : closer modest dishonor)
    (otherExtreme : governed dishonor)
    (transfer : ∀ a b, closer a b → governed b → governed a) :
    governed modest := transfer modest dishonor nearness otherExtreme

/-- II-II.129.2, s. c.. The contrary cites Ethics II on great honors. Aquinas acknowledges an unnamed moderation concerning lesser honors, alongside the special virtue regarding great honors. The proof distinguishes being reasonably ordered from belonging to the latter special matter. -/
theorem a_modest_honor_can_admit_moderation_while_falling_outside_the_specific_matter_aristotle_assigns_to_magnanimity
    {H : Type}
    (measured great matterOfMagnanimity : H → Prop)
    (modest : H)
    (proportion : measured modest)
    (small : ¬ great modest)
    (proper : ∀ h, matterOfMagnanimity h → great h) :
    ∃ h, measured h ∧ ¬ matterOfMagnanimity h := Aquinas.MagnanimityAndHonor.moderation_about_an_ordinary_honor_falls_outside_the_specific_matter_of_magnanimity measured great matterOfMagnanimity modest proportion small proper

/-- II-II.129.2, ad 1. Aquinas concedes that magnitude is incidental to honor considered simply. He argues it changes the difficulty of rational moderation. That variation is compatible with a shared description under the genus of honor. -/
theorem one_description_of_honor_can_cover_two_instances_with_unequal_difficulty_of_rational_use
    {H : Type}
    (honor : H → Prop)
    (difficulty : H → Nat)
    (greater lesser : H)
    (shared : honor greater ∧ honor lesser)
    (difference : difficulty lesser < difficulty greater) :
    (honor greater ∧ honor lesser) ∧ difficulty lesser ≠ difficulty greater := ⟨shared,Nat.ne_of_lt difference⟩

/-- II-II.129.2, ad 2. The reply distinguishes anger and other passions from external goods such as wealth and honor. Aquinas observes that moderate amounts can still be sought intensively for their practical use. This supplies a contrast case for the proposed uniformity. -/
theorem ordinary_external_goods_can_pose_a_real_difficulty_of_use_even_where_a_mild_passion_presents_little_difficulty
    {M : Type}
    (ordinary appreciablyDifficult : M → Prop)
    (externalGood mildMovement : M)
    (first : ordinary externalGood ∧ appreciablyDifficult externalGood)
    (second : ordinary mildMovement ∧ ¬ appreciablyDifficult mildMovement) :
    ¬ (∀ a b, ordinary a → ordinary b → appreciablyDifficult a → appreciablyDifficult b) := fun h => second.2 (h externalGood mildMovement first.1 second.1 first.2)

/-- II-II.129.2, ad 3. Aquinas applies the difference between an honor and virtue’s adequate reward. This explains how someone may receive even great human honors with moderation. The earlier result on visible honor gives the required limit of their testimonial function. -/
theorem a_great_human_honor_can_manifest_virtue_without_being_an_adequate_repayment_for_it
    {A : Type}
    (manifestsVirtue fullyRepaysVirtue : A → Prop)
    (greatHonor : A)
    (sign : manifestsVirtue greatHonor)
    (inadequate : ¬ fullyRepaysVirtue greatHonor) :
    ¬ (∀ a, manifestsVirtue a → fullyRepaysVirtue a) := Aquinas.SignsOfHonorAndExcellenceInAParticularRespectDisputed.a_visible_sign_can_make_virtue_known_without_being_its_adequate_reward manifestsVirtue fullyRepaysVirtue greatHonor sign inadequate

end Aquinas.TheGreatDeedAndTheHonorGivenForItDisputed
