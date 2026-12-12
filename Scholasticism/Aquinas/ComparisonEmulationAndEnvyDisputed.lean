import Scholasticism.Aquinas.ConsentAndTheDaughtersOfAcediaDisputed
import Scholasticism.Aquinas.CharityAndEnvy

namespace Aquinas.ComparisonEmulationAndEnvyDisputed

/-- II-II.36.1, arg. 1. The objection takes another’s happiness to be good and treats that judgment as ruling out the formal object of all sorrow in the envious person. -/
theorem the_objection_from_gregory_treats_the_neighbors_good_and_the_envious_persons_apparent_evil_under_one_description
    {A G : Type}
    (hasObject : A → G)
    (joyfulGood apparentEvil : G → Prop)
    (sorrow : A → Prop)
    (envy : A)
    (prosperity : G)
    (gregory : hasObject envy = prosperity)
    (good : joyfulGood prosperity)
    (sameDescription : ∀ g, joyfulGood g → ¬ apparentEvil g)
    (appetite : ∀ a, sorrow a → apparentEvil (hasObject a)) :
    ¬ sorrow envy := fun h => sameDescription prosperity good (gregory ▸ appetite envy h)

/-- II-II.36.1, arg. 2. The objection combines the tendency to envy peers with similarity as a cause of pleasure and takes the latter effect to exclude sorrow over that comparison. -/
theorem the_objection_from_aristotle_treats_similarity_as_causing_only_pleasure_in_the_comparison_with_a_peer
    {A : Type}
    (peerComparison pleasant sorrow : A → Prop)
    (comparison : A)
    (aristotle : peerComparison comparison)
    (likeness : ∀ a, peerComparison a → pleasant a)
    (excludes : ∀ a, pleasant a → ¬ sorrow a) :
    ¬ sorrow comparison := excludes comparison (likeness comparison aristotle)

/-- II-II.36.1, arg. 3. The objector appeals to those close to honor or reputed wise. Exclusion of sorrow would require the tendency of those in great need to be a necessary condition. -/
theorem a_small_shortfall_challenges_the_claim_that_sorrow_requires_a_great_deficiency
    {P : Type}
    (envies gravelyDeficient grieves : P → Prop)
    (rival : P)
    (smallShortfall : ¬ gravelyDeficient rival)
    (seeksHonor : envies rival)
    (strengthening : ∀ p, grieves p → gravelyDeficient p) :
    ∃ p, envies p ∧ ¬ grieves p := ⟨rival, seeksHonor, fun h => smallShortfall (strengthening rival h)⟩

/-- II-II.36.1, arg. 4. The objector takes recollection of former goods as pleasant and argues that an occurrence caused by the same recollection cannot be sorrow. -/
theorem the_objection_from_memory_assumes_one_unchanging_description_of_the_previously_possessed_good
    {M : Type}
    (recallsPossessed occasionsPleasure occasionsEnvy occasionsSorrow : M → Prop)
    (memory : M)
    (recollection : recallsPossessed memory)
    (envy : occasionsEnvy memory)
    (pleasure : ∀ x, recallsPossessed x → occasionsPleasure x)
    (exclusive : ∀ x, occasionsPleasure x → ¬ occasionsSorrow x) :
    occasionsEnvy memory ∧ ¬ occasionsSorrow memory := ⟨envy, exclusive memory (pleasure memory recollection)⟩

/-- II-II.36.1, s. c.. The opposing authority classifies envy as sorrow over another’s good, which yields the more general classification as a sorrow. -/
theorem damascenes_definition_places_sorrow_among_the_features_of_each_instance_of_envy
    {A : Type}
    (envious sorrowAtAnothersGood sorrow : A → Prop)
    (damascene : ∀ a, envious a → sorrowAtAnothersGood a)
    (species : ∀ a, sorrowAtAnothersGood a → sorrow a) :
    ∀ a, envious a → sorrow a := fun a h => species a (damascene a h)

/-- II-II.36.1, ad 1. Aquinas answers Gregory’s objection by indexing the good and the apparent evil to different persons. The earlier comparison supplies a concrete object of both descriptions. -/
theorem one_good_can_belong_to_a_neighbor_and_occasion_sorrow_under_an_appraisal_of_comparative_loss
    {G : Type}
    (neighborGood seemsToReduceStanding occasionsSorrow : G → Prop)
    (honor : G)
    (neighborsDistinction : neighborGood honor)
    (comparison : seemsToReduceStanding honor)
    (appraisal : ∀ g, seemsToReduceStanding g → occasionsSorrow g) :
    ∃ g, neighborGood g ∧ occasionsSorrow g := Aquinas.CharityAndEnvy.anothers_excellence_can_be_seen_as_a_loss_of_ones_own_standing neighborGood seemsToReduceStanding occasionsSorrow honor neighborsDistinction comparison appraisal

/-- II-II.36.1, ad 2. Aquinas restricts the comparison to a person one wants to equal or surpass, explaining his example of a king and a commoner distant in station. -/
theorem the_scope_of_rivalry_follows_the_scope_of_the_comparison_a_person_actually_seeks
    {P : Type}
    (envies seeksToMatch : P → P → Prop)
    (commoner king : P)
    (distanceInRank : ¬ seeksToMatch commoner king)
    (rivalry : ∀ p q, envies p q → seeksToMatch p q) :
    ¬ envies commoner king := fun h => distanceInRank (rivalry commoner king h)

/-- II-II.36.1, ad 3. The small shortfall of a close rival matters to one seeking precedence. An elementary order model proves that a rival one step below can overtake a fixed measure in two steps, even as that measure remains constant. -/
theorem a_neighbors_gain_can_reverse_relative_precedence_while_ones_own_measure_remains_fixed (n : Nat) :
    let own := n + 1
    let rivalBefore := n
    let rivalAfter := n + 2
    rivalBefore < own ∧ own < rivalAfter := by
  dsimp
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self (n + 1)⟩

/-- II-II.36.1, ad 4. Aquinas distinguishes its former possession, its present loss, and its possession by another estimated to surpass the remembering person. -/
theorem the_same_past_good_can_occur_under_three_different_aspects_in_recollection
    {G : Type}
    (formerlyHeld lost nowHeldByRival : G → Prop)
    (pleasantAsFormer sorrowfulAsLost enviedAsSurpassed : G → Prop)
    (prize : G)
    (history : formerlyHeld prize ∧ lost prize ∧ nowHeldByRival prize)
    (pleasure : ∀ g, formerlyHeld g → pleasantAsFormer g)
    (grief : ∀ g, lost g → sorrowfulAsLost g)
    (rivalry : ∀ g, nowHeldByRival g → enviedAsSurpassed g) :
    pleasantAsFormer prize ∧ sorrowfulAsLost prize ∧ enviedAsSurpassed prize := ⟨pleasure prize history.1, grief prize history.2.1, rivalry prize history.2.2⟩

/-- II-II.36.2, arg. 1. The objection treats Jerome’s recommended rivalry among school companions as an instance of envy proper and assumes no sin should be recommended. -/
theorem jeromes_educational_advice_would_give_a_counterexample_if_his_word_signified_envy_in_the_strict_sense
    {A : Type}
    (recommends strictEnvy sinful : A → Prop)
    (schoolRivalry : A)
    (jerome : recommends schoolRivalry)
    (reading : strictEnvy schoolRivalry)
    (education : ∀ a, recommends a → ¬ sinful a) :
    ∃ a, strictEnvy a ∧ ¬ sinful a := ⟨schoolRivalry, reading, education schoolRivalry jerome⟩

/-- II-II.36.2, arg. 2. The objection treats lament at a wicked ruler’s accession in Proverbs 29 as blameless sorrow over another person’s good and uses the broad definition to classify it. -/
theorem the_objection_from_proverbs_counts_concern_over_the_wickeds_rule_as_envy_under_a_broad_definition
    {A : Type}
    (apprehendsOthersGood envious sinful : A → Prop)
    (lament : A)
    (proverbs : apprehendsOthersGood lament)
    (legitimate : ¬ sinful lament)
    (broadReading : ∀ a, apprehendsOthersGood a → envious a) :
    ∃ a, envious a ∧ ¬ sinful a := ⟨lament, broadReading lament proverbs, legitimate⟩

/-- II-II.36.2, arg. 3. The psalm supplies the praised zeal. To refute the judgment on envy the objector must include this instance of zeal in envy. -/
theorem the_argument_from_zeal_for_the_house_of_god_requires_the_good_zeal_to_be_an_instance_of_envy
    {A : Type}
    (zeal praised envy : A → Prop)
    (devotion : A)
    (psalm : zeal devotion ∧ praised devotion)
    (extension : ∀ a, zeal a → envy a) :
    ∃ a, envy a ∧ praised a := ⟨devotion, extension devotion psalm.1, psalm.2⟩

/-- II-II.36.2, arg. 4. Gregory describes painful bodily consequences. The objection takes having a penal aspect as excluding any culpable aspect in the same act. -/
theorem classifying_envys_bodily_affliction_as_a_penalty_excludes_fault_only_on_an_exclusive_reading
    {A : Type}
    (hasPain punitive culpable : A → Prop)
    (envy : A)
    (gregory : hasPain envy)
    (penalty : ∀ a, hasPain a → punitive a)
    (exclusivity : ∀ a, punitive a → ¬ culpable a) :
    ¬ culpable envy := exclusivity envy (penalty envy gregory)

/-- II-II.36.2, s. c.. The opposing text reads Galatians 5 as prohibiting mutual envy, grounding the judgment on the act so described. -/
theorem galatians_prohibits_mutual_envy_in_its_warning_against_the_desire_for_empty_glory
    {A : Type}
    (mutualEnvy forbidden wrongful : A → Prop)
    (galatians : ∀ a, mutualEnvy a → forbidden a)
    (norm : ∀ a, forbidden a → wrongful a) :
    ∀ a, mutualEnvy a → wrongful a := fun a h => norm a (galatians a h)

/-- II-II.36.2, ad 1. Aquinas interprets Jerome’s word as zeal for one’s own progress in company with those more advanced. -/
theorem emulation_of_a_successful_fellow_student_can_aim_at_growth_without_regretting_the_students_success
    {A : Type}
    (wantsProgress resentsSuccess strictEnvy : A → Prop)
    (emulation : A)
    (aim : wantsProgress emulation)
    (goodWill : ¬ resentsSuccess emulation)
    (envy : ∀ a, strictEnvy a → resentsSuccess a) :
    wantsProgress emulation ∧ ¬ strictEnvy emulation := ⟨aim, fun h => goodWill (envy emulation h)⟩

/-- II-II.36.2, ad 2. The reply places the people’s sorrow in the first of the four cases it distinguished. The earlier theorem on dangerous power applies to this object. -/
theorem the_concern_described_in_proverbs_can_be_about_harm_to_the_community
    {A : Type}
    (fearsHarm resentsExcellence envious : A → Prop)
    (concern : A)
    (danger : fearsHarm concern)
    (noRivalry : ¬ resentsExcellence concern)
    (formalObject : ∀ a, envious a → resentsExcellence a) :
    fearsHarm concern ∧ ¬ envious concern := Aquinas.CharityAndEnvy.sorrow_at_someones_dangerous_power_need_not_be_envy fearsHarm resentsExcellence envious concern danger noRivalry formalObject

/-- II-II.36.2, ad 3. Aquinas allows praiseworthy zeal while holding that envy in its proper sense concerns a good of which charity should approve. -/
theorem a_zeal_for_honorable_goods_supplies_a_counterexample_to_treating_all_zeal_as_envy
    {A : Type}
    (zeal praiseworthy envy : A → Prop)
    (seeksWisdom : A)
    (emulation : zeal seeksWisdom)
    (honorableGood : praiseworthy seeksWisdom)
    (envysObject : ∀ a, envy a → ¬ praiseworthy a) :
    ¬ (∀ a, zeal a → envy a) := fun h => envysObject seeksWisdom (h seeksWisdom emulation) honorableGood

/-- II-II.36.2, ad 4. The reply distinguishes the fault of grieving at another’s good from the painful adjunct Gregory describes. -/
theorem an_act_can_be_culpable_by_its_object_and_afflictive_by_a_concomitant_effect
    {A : Type}
    (wrongfulObject painfulAdjunct culpable afflictive : A → Prop)
    (actOfEnvy : A)
    (objectOfSorrow : wrongfulObject actOfEnvy)
    (pain : painfulAdjunct actOfEnvy)
    (fault : ∀ a, wrongfulObject a → culpable a)
    (suffering : ∀ a, painfulAdjunct a → afflictive a) :
    ∃ a, culpable a ∧ afflictive a := ⟨actOfEnvy, fault actOfEnvy objectOfSorrow, suffering actOfEnvy pain⟩

end Aquinas.ComparisonEmulationAndEnvyDisputed
