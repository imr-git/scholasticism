import Scholasticism.Lombard.WisdomAndConnectedVirtuesArguments
import Scholasticism.Aquinas.MoralSinGravity
import Scholasticism.Aquinas.ContraryAimsAndTheCircumstancesOfFault

namespace Aquinas.CommonLiabilityAndUnequalDisorders

/-- I-II.73.1, arg. 1. James 2:10 gives liability. The objector equates liability before the whole law with committing every offense it prohibits. -/
theorem james_yields_the_commission_of_every_fault_only_if_general_liability_entails_every_particular_transgression
    {P C : Type}
    (person : P)
    (first : C)
    (violates : P → C → Prop)
    (answerable : P → Prop)
    (caseOfBreach : violates person first)
    (james : ∀ p c, violates p c → answerable p)
    (proposed : ∀ p, answerable p → ∀ c, violates p c) :
    ∀ c, violates person c := proposed person (james person first caseOfBreach)

/-- I-II.73.1, ad 1. James 2:11 traces both commands to the same speaker. Liability to the lawgiver is compatible with a distinct command which has not been broken. -/
theorem transgressing_one_of_two_commands_from_one_lawgiver_can_incur_liability_to_him_without_committing_the_other_transgression
    {P C L : Type}
    (person : P)
    (first second : C)
    (giver : C → L)
    (violates : P → C → Prop)
    (liableTo : P → L → Prop)
    (sameGiver : giver first = giver second)
    (breaches : violates person first ∧ ¬ violates person second)
    (accountability : ∀ p c, violates p c → liableTo p (giver c)) :
    (liableTo person (giver second) ∧ ¬ violates person second) ∧ ¬ (∀ p c, liableTo p (giver c) → violates p c) := by
  have h : liableTo person (giver second) := sameGiver ▸ accountability person first breaches.1
  exact ⟨⟨h,breaches.2⟩,fun all => breaches.2 (all person second h)⟩

/-- I-II.73.1, arg. 2. The objection needs both the connection of virtues and the premise that every missing virtue is replaced by its opposite. -/
theorem losing_every_perfect_virtue_implies_possessing_every_opposed_vice_only_if_absence_of_each_virtue_entails_its_specific_contrary
    {V : Type}
    (first : V)
    (hasVirtue hasOpposite : V → Prop)
    (loss : ¬ hasVirtue first)
    (connection : ∀ v, hasVirtue v → hasVirtue first)
    (contrary : ∀ v, ¬ hasVirtue v → hasOpposite v) :
    ∀ v, hasOpposite v := fun v => contrary v (fun h => loss (connection v h))

/-- I-II.73.1, ad 2. The reply distinguishes venial acts, grave aversion, repeated acts generating a contrary habit, and loss of perfected virtue through lost prudence. The remaining inclination blocks an inference to every vice. -/
theorem a_single_grave_act_can_remove_an_infused_virtue_while_an_acquired_disposition_and_some_virtuous_inclinations_remain
    {P : Type}
    (person : P)
    (turnsAway infused acquiredInclination contraryHabit : P → Prop)
    (grave : turnsAway person)
    (union : ∀ p, turnsAway p → ¬ infused p)
    (remains : acquiredInclination person)
    (excludes : ∀ p, acquiredInclination p → ¬ contraryHabit p) :
    (¬ infused person ∧ acquiredInclination person ∧ ¬ contraryHabit person) ∧ ¬ (∀ p, ¬ infused p → contraryHabit p) := by
  have i := union person grave
  have h := excludes person remains
  exact ⟨⟨i,remains,h⟩,fun all => h (all person i)⟩

/-- I-II.73.1, arg. 3. The objection takes love of God as source of virtues and self-love as source of sins, then transfers the connection. -/
theorem the_two_cities_analogy_requires_every_family_with_one_origin_to_share_the_connection_ascribed_to_the_virtues
    {F : Type}
    (virtues vices : F)
    (oneRoot connected : F → Prop)
    (roots : oneRoot virtues ∧ oneRoot vices)
    (goodFamily : connected virtues)
    (analogy : ∀ x y, oneRoot x → oneRoot y → connected x → connected y) :
    connected vices := analogy virtues vices roots.1 roots.2 goodFamily

/-- I-II.73.1, ad 3. Augustine opposes the loves founding the cities. Aquinas distinguishes the unifying effect of divine love from a search for diverse goods for self. -/
theorem self_love_can_extend_to_two_incompatible_temporal_goods_so_a_common_origin_does_not_necessitate_joint_pursuit
    {P G : Type}
    (person : P)
    (first second : G)
    (lovesSelf : P → Prop)
    (seeks : P → G → Prop)
    (caseOfLove : lovesSelf person ∧ seeks person first)
    (incompatible : ∀ p, seeks p first → ¬ seeks p second) :
    (lovesSelf person ∧ ¬ seeks person second) ∧ ¬ (∀ p, lovesSelf p → ∀ g, seeks p g) := by
  have no := incompatible person caseOfLove.2
  exact ⟨⟨caseOfLove.1,no⟩,fun all => no (all person caseOfLove.1 second)⟩

/-- I-II.73.1, s. c.. Aristotle supplies contrary vices. Their inability to coexist under the same respect rules out necessary joint possession. -/
theorem one_person_with_one_of_two_contrary_vices_is_a_counterexample_to_their_universal_connection
    {P : Type}
    (person : P)
    (first second : P → Prop)
    (realized : first person)
    (contrary : ∀ p, first p → ¬ second p) :
    ¬ (∀ p, first p → second p) := fun all => contrary person realized (all person realized)

/-- I-II.73.1, co.. The search for different apparent goods, sometimes contrary to each other, defeats the connection proposed from their shared disorder. -/
theorem the_aim_of_hoarding_can_exclude_the_contrary_aim_while_each_instance_of_disorder_still_departs_from_reason
    {P : Type}
    (miser : P)
    (departs hoards squanders : P → Prop)
    (exampleOfHoarding : departs miser ∧ hoards miser)
    (contrary : ∀ p, hoards p → ¬ squanders p) :
    (departs miser ∧ ¬ squanders miser) ∧ ¬ (∀ p, departs p → squanders p) := ⟨⟨exampleOfHoarding.1,contrary miser exampleOfHoarding.2⟩,Aquinas.MoralSinGravity.two_vices_can_tend_to_incompatible_objects departs hoards squanders miser exampleOfHoarding contrary⟩

/-- I-II.73.2, arg. 1. The objection treats committing the forbidden as an equal ground of reproach. Aquinas later asks whether the forbidden acts embody different disorders. -/
theorem measuring_every_fault_solely_by_the_common_verdict_of_illicitness_equalizes_gravity_only_on_that_measure
    {A G : Type}
    (x y : A)
    (forbidden : A → Prop)
    (gravity : A → G)
    (common : G)
    (cases : forbidden x ∧ forbidden y)
    (booleanMeasure : ∀ a, forbidden a → gravity a = common) :
    gravity x = gravity y := (booleanMeasure x cases.1).trans (booleanMeasure y cases.2).symm

/-- I-II.73.2, ad 1. Lombard’s treatment of James with Augustine allows shared opposition to charity and different gravity. Aquinas says a greater disorder makes an act more illicit. The latter adds the measuring principle. -/
theorem measuring_gravity_by_degree_of_disorder_exposes_a_limit_of_the_simple_forbidden_permitted_division
    {A : Type}
    (lighter graver : A)
    (forbidden opposesCharity : A → Prop)
    (disorder gravity : A → Nat)
    (both : forbidden lighter ∧ forbidden graver)
    (commonFault : ∀ a, forbidden a → opposesCharity a)
    (more : disorder lighter < disorder graver)
    (measure : ∀ a, gravity a = disorder a) :
    gravity lighter < gravity graver ∧ ¬ (∀ x y, opposesCharity x → opposesCharity y → gravity x = gravity y) := by
  have unequal : gravity lighter < gravity graver := by simpa only [measure] using more
  exact ⟨unequal,Lombard.a_common_violation_of_charity_does_not_make_every_fault_equally_grave lighter graver opposesCharity gravity ⟨commonFault lighter both.1,commonFault graver both.2⟩ unequal⟩

/-- I-II.73.2, arg. 2. Cicero compares transgression to crossing a boundary. The binary question of crossing omits how far the departure extends. -/
theorem two_positions_can_both_cross_the_same_line_while_their_distances_beyond_it_differ
    :
    (0 < (1 : Nat) ∧ 0 < (3 : Nat)) ∧ (1 : Nat) < 3 := by decide

/-- I-II.73.2, ad 2. The direct answer restricts the preceding inference to pure privation. The main answer illustrates it by covering a lamp after a first covering already excludes every ray. -/
theorem the_binary_model_of_total_darkness_allows_different_numbers_of_coverings_to_have_the_same_effect_when_one_already_blocks_all_light
    {A : Type}
    (oneCover severalCovers : A)
    (light : A → Nat)
    (covers : A → Nat)
    (complete : light oneCover = 0 ∧ light severalCovers = 0)
    (added : covers oneCover < covers severalCovers) :
    light oneCover = light severalCovers ∧ oneCover ≠ severalCovers := ⟨complete.1.trans complete.2.symm,fun eq => Nat.lt_irrefl _ (eq ▸ added)⟩

/-- I-II.73.2, arg. 3. The objection cites Cicero on equal virtues. A further relation is needed to infer an equality of faults. -/
theorem equalizing_faults_from_their_opposed_virtues_requires_that_equality_of_the_opposites_determine_equality_of_gravity
    {A V K : Type}
    (x y : A)
    (opposedVirtue : A → V)
    (worth : V → K)
    (gravity : A → K)
    (equality : worth (opposedVirtue x) = worth (opposedVirtue y))
    (transfer : ∀ a b, worth (opposedVirtue a) = worth (opposedVirtue b) → gravity a = gravity b) :
    gravity x = gravity y := transfer x y equality

/-- I-II.73.2, ad 3. The reply distinguishes proportion in one person, dignity among virtues and attainment among persons. A numerical example witnesses two different individual measures while the two virtues covary in each person. -/
theorem proportional_equality_within_one_person_can_hold_even_when_two_people_possess_one_virtue_to_different_degrees
    :
    ∃ a b : Nat, a < b ∧ a + a < b + b ∧ a + a = 2 * a ∧ b + b = 2 * b := by exact ⟨1,2,by decide⟩

/-- I-II.73.2, s. c.. John 19:11 distinguishes the greater sin of the one handing Jesus over from Pilate’s own fault. The argument uses both the comparison and Pilate’s liability. -/
theorem christs_comparison_before_pilate_yields_two_wrongdoing_agents_whose_faults_are_unequal
    {P : Type}
    (pilate deliverer : P)
    (atFault : P → Prop)
    (gravity : P → Nat)
    (liable : atFault pilate ∧ atFault deliverer)
    (judgment : gravity pilate < gravity deliverer) :
    (atFault pilate ∧ atFault deliverer) ∧ ¬ (∀ x y, atFault x → atFault y → gravity x = gravity y) := ⟨liable,fun all => Nat.ne_of_lt judgment (all pilate deliverer liable.1 liable.2)⟩

/-- I-II.73.2, co.. The central answer distinguishes the absence of every remnant, as in total darkness, from an impairment compatible with some remaining order. In a numerical instance, subtracting the smaller remainder gives the greater deficit. -/
theorem two_partial_losses_can_each_leave_some_order_and_yet_differ_in_the_amount_of_order_lost
    :
    ∃ due smaller larger : Nat, 0 < smaller ∧ smaller < larger ∧ larger < due ∧ due - smaller ≠ due - larger := by
  obtain ⟨d,s,l,positive,apart,within,deficits⟩ := Aquinas.MoralSinGravity.partial_privation_can_differ_in_degree
  exact ⟨d,s,l,positive,apart,within,(Nat.ne_of_lt deficits).symm⟩

end Aquinas.CommonLiabilityAndUnequalDisorders
