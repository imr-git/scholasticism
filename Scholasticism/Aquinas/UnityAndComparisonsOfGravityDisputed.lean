import Scholasticism.Aquinas.TruthMannerAndContentionDisputed
import Scholasticism.Aquinas.CharityAndSchism

namespace Aquinas.UnityAndComparisonsOfGravityDisputed

/-- II-II.39.1, arg. 1. The objection joins Pope Pelagius on division to Isaiah 59 on separation through sin, taking the latter use of division as sufficient for the specific vice. -/
theorem isaiahs_account_of_separation_supports_the_generalization_only_if_every_separation_counts_as_schism
    {A : Type}
    (sin separates schism : A → Prop)
    (isaiah : ∀ a, sin a → separates a)
    (unrestrictedMeaning : ∀ a, separates a → schism a) :
    ∀ a, sin a → schism a := fun a h => unrestrictedMeaning a (isaiah a h)

/-- II-II.39.1, arg. 2. Ambrose is cited for sin as disobedience to divine commands. The objection treats that as equivalent to the specific refusal of ecclesial communion. -/
theorem the_objection_from_ambrose_would_classify_every_fault_as_schism_if_any_disobedience_were_sufficient
    {A : Type}
    (sin disobedience schism : A → Prop)
    (ambrose : ∀ a, sin a → disobedience a)
    (sufficiency : ∀ a, disobedience a → schism a) :
    ∀ a, sin a → schism a := fun a h => sufficiency a (ambrose a h)

/-- II-II.39.1, arg. 3. The objection points to division in both heresy and schism and treats this effect as a sufficient mark of identity. -/
theorem sharing_the_effect_of_division_would_identify_two_vices_only_if_that_effect_determined_the_kind
    {K R : Type}
    (effect : K → R)
    (schism heresy : K)
    (separation : R)
    (schismaticEffect : effect schism = separation)
    (hereticalEffect : effect heresy = separation)
    (determinesKind : ∀ a b, effect a = effect b → a = b) :
    schism = heresy := determinesKind schism heresy (schismaticEffect.trans hereticalEffect.symm)

/-- II-II.39.1, s. c.. Augustine’s account against Faustus supplies a case of division in assembly that need involve neither different doctrine nor a different rite. -/
theorem augustines_example_allows_rupture_of_communion_while_professed_belief_and_rite_are_shared
    {P : Type}
    (separates sharesFaith sharesRite departsInDoctrine : P → Prop)
    (person : P)
    (augustine : separates person ∧ sharesFaith person ∧ sharesRite person)
    (contrast : ∀ p, sharesFaith p → ¬ departsInDoctrine p) :
    ∃ p, separates p ∧ sharesRite p ∧ ¬ departsInDoctrine p := ⟨person, augustine.1, augustine.2.2, contrast person augustine.2.1⟩

/-- II-II.39.1, ad 1. Aquinas interprets Isaiah’s division as a possible consequence outside the intention of the person who turns to a mutable good. -/
theorem an_incidental_division_following_a_disordered_choice_can_fall_short_of_the_intent_specifying_schism
    {A : Type}
    (divides intendsSeparation schismProper : A → Prop)
    (choice : A)
    (incident : divides choice)
    (otherAim : ¬ intendsSeparation choice)
    (specification : ∀ a, schismProper a → intendsSeparation a) :
    divides choice ∧ ¬ schismProper choice := Aquinas.CharityAndSchism.disrupting_unity_as_an_intended_end_differs_from_incidental_disagreement divides intendsSeparation schismProper choice incident otherAim specification

/-- II-II.39.1, ad 2. Aquinas distinguishes an ordinary breach of a command from obstinate contempt and refusal to submit to ecclesial judgment. -/
theorem disobedience_without_refusal_of_judgment_furnishes_the_reply_with_a_counterexample
    {A : Type}
    (disobeys refusesJudgment schismProper : A → Prop)
    (breach : A)
    (disobedience : disobeys breach)
    (acceptsJudgment : ¬ refusesJudgment breach)
    (rebellion : ∀ a, schismProper a → refusesJudgment a) :
    ¬ (∀ a, disobeys a → schismProper a) := fun h => acceptsJudgment (rebellion breach (h breach disobedience))

/-- II-II.39.1, ad 3. Aquinas distinguishes the direct objects, citing Jerome on the possibility of an initial rupture before the development of a justifying doctrine. -/
theorem a_one_way_inclusion_from_heresy_to_schism_can_coexist_with_an_earlier_rupture_before_doctrinal_departure
    {P : Type}
    (schismatic heretical sharesDoctrine : P → Prop)
    (initial : P)
    (inclusion : ∀ p, heretical p → schismatic p)
    (rupture : schismatic initial)
    (unchangedBelief : sharesDoctrine initial)
    (opposition : ∀ p, sharesDoctrine p → ¬ heretical p) :
    (∀ p, heretical p → schismatic p) ∧ ¬ (∀ p, schismatic p → heretical p) := ⟨inclusion, fun h => opposition initial unchangedBelief (h initial rupture)⟩

/-- II-II.39.2, arg. 1. The objection compares the accounts in Exodus 32 and Numbers 16 under its reading of Deuteronomy 25. The inference from unusual consequence to greater intrinsic fault requires order reflection. -/
theorem the_comparison_between_exodus_and_numbers_requires_an_order_reflecting_reading_of_the_narrated_consequences
    {F P : Type}
    (consequence : F → P)
    (moreSevere : P → P → Prop)
    (graver : F → F → Prop)
    (schism idolatry : F)
    (comparison : moreSevere (consequence schism) (consequence idolatry))
    (reflection : ∀ x y, moreSevere (consequence x) (consequence y) → graver x y) :
    graver schism idolatry := reflection schism idolatry comparison

/-- II-II.39.2, arg. 2. Invoking Aristotle’s comparison of common and individual good, the objection treats personal belief as the immediate good opposed by unbelief. -/
theorem the_objection_from_the_common_good_compares_ecclesial_unity_to_the_good_of_a_single_believer
    {G F : Type}
    (objectOf : F → G)
    (greater : G → G → Prop)
    (graver : F → F → Prop)
    (schism unbelief : F)
    (common personal : G)
    (church : objectOf schism = common)
    (privateReading : objectOf unbelief = personal)
    (aristotle : greater common personal)
    (rank : ∀ x y, greater (objectOf x) (objectOf y) → graver x y) :
    graver schism unbelief := rank schism unbelief (by simpa [church, privateReading] using aristotle)

/-- II-II.39.2, arg. 3. The objection transfers the priority of charity over faith to the ranking of the two opposed faults without distinguishing the object of charity engaged in each. -/
theorem the_objection_from_charitys_excellence_requires_each_offense_to_oppose_the_virtue_under_its_highest_object
    {V F : Type}
    (higherVirtue : V → V → Prop)
    (contrary : F → V)
    (graver : F → F → Prop)
    (charity faith : V)
    (schism unbelief : F)
    (charitysRank : higherVirtue charity faith)
    (division : contrary schism = charity)
    (rejection : contrary unbelief = faith)
    (transfer : ∀ x y, higherVirtue (contrary x) (contrary y) → graver x y) :
    graver schism unbelief := transfer schism unbelief (by simpa [division, rejection] using charitysRank)

/-- II-II.39.2, s. c.. The argument applies Jerome’s distinction between separation and added doctrinal error, together with the rule that the added disorder increases gravity under the comparison. -/
theorem the_opposing_argument_counts_doctrinal_departure_as_an_additional_disorder_in_the_comparison
    {F : Type}
    (addsErrorTo graver : F → F → Prop)
    (heresy schism : F)
    (jerome : addsErrorTo heresy schism)
    (addedDisorder : ∀ x y, addsErrorTo x y → graver x y) :
    graver heresy schism := addedDisorder heresy schism jerome

/-- II-II.39.2, ad 1. Among the replies to the scriptural comparisons, Aquinas observes that the ten tribes are described in Kings in connection with both separation and idolatry. The case cannot isolate a single fault. -/
theorem the_ten_tribes_example_does_not_isolate_the_consequence_of_separation_alone
    {E : Type}
    (division idolatry separationAlone : E → Prop)
    (tenTribes : E)
    (kings : division tenTribes ∧ idolatry tenTribes)
    (isolation : ∀ e, separationAlone e → ¬ idolatry e) :
    division tenTribes ∧ ¬ separationAlone tenTribes := ⟨kings.1, fun h => isolation tenTribes h kings.2⟩

/-- II-II.39.2, ad 2. Aquinas distinguishes a community’s immanent order and its extrinsic end. In his theological comparison ecclesial unity is ordered to divine truth. -/
theorem the_common_good_of_a_community_may_exceed_a_members_good_yet_be_ordered_to_a_higher_end
    {G : Type}
    (outranks : G → G → Prop)
    (divineTruth ecclesialUnity membersGood : G)
    (commonGood : outranks ecclesialUnity membersGood)
    (finalEnd : outranks divineTruth ecclesialUnity)
    (transitivity : ∀ x y z, outranks x y → outranks y z → outranks x z) :
    outranks divineTruth membersGood ∧ outranks ecclesialUnity membersGood := ⟨transitivity divineTruth ecclesialUnity membersGood finalEnd commonGood, commonGood⟩

/-- II-II.39.2, ad 3. The reply distinguishes ecclesial unity as a neighborly good from divine goodness as charity’s principal object, and compares the former to the object of faith. -/
theorem a_comparison_with_charitys_secondary_object_does_not_measure_every_offense_against_its_principal_object
    {G F : Type}
    (objectOf : F → G)
    (outranks : G → G → Prop)
    (graverByKind : F → F → Prop)
    (unbelief division : F)
    (divineTruth sharedUnity : G)
    (faith : objectOf unbelief = divineTruth)
    (charitySecondary : objectOf division = sharedUnity)
    (order : outranks divineTruth sharedUnity)
    (measure : ∀ x y, outranks (objectOf x) (objectOf y) → graverByKind x y) :
    graverByKind unbelief division := measure unbelief division (by simpa [faith, charitySecondary] using order)

end Aquinas.UnityAndComparisonsOfGravityDisputed
