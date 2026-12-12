import Scholasticism.Aquinas.ScopeAndWitnessInCorrectionDisputed
import Scholasticism.Aquinas.CharityAndHatred

namespace Aquinas.HatredAndTheDescriptionOfItsObjectDisputed

/-- II-II.34.1, arg. 1. The objector joins Dionysius on the lovable good and beautiful to divine goodness and excludes hatred of God taken under that description. -/
theorem dionysiuss_universal_lovableness_applies_to_the_divine_good_under_the_judgment_of_goodness
    {P O : Type}
    (goodnessItself : O → Prop)
    (lovesAsGood hatesAsGood : P → O → Prop)
    (god : O)
    (divine : goodnessItself god)
    (dionysius : ∀ p x, goodnessItself x → lovesAsGood p x)
    (opposition : ∀ p x, lovesAsGood p x → ¬ hatesAsGood p x) :
    ∀ p, ¬ hatesAsGood p god := fun p => opposition p god (dionysius p god divine)

/-- II-II.34.1, arg. 2. The objection joins a text Aquinas labels apocryphal Ezra to John 14 on God as truth. The proof retains the description under which the predicate is transferred. -/
theorem the_identification_of_god_with_truth_transfers_ezras_claim_when_truth_is_taken_as_the_object
    {P O : Type}
    (welcomes : P → O → Prop)
    (truth god : O)
    (ezraReading : ∀ p, welcomes p truth)
    (john : god = truth) :
    ∀ p, welcomes p god := fun p => john.symm ▸ ezraReading p

/-- II-II.34.1, arg. 3. The objection reads God’s drawing all things to himself as excluding every possible sense of a creature’s aversion. -/
theorem dionysiuss_conversion_of_all_to_god_excludes_aversion_only_under_a_univocal_reading_of_the_two_relations
    {P : Type}
    (naturallyTendsToGod mayHateInSomeRespect : P → Prop)
    (dionysius : ∀ p, naturallyTendsToGod p)
    (proposedContrariety : ∀ p, naturallyTendsToGod p → ¬ mayHateInSomeRespect p) :
    ∀ p, ¬ mayHateInSomeRespect p := fun p => proposedContrariety p (dionysius p)

/-- II-II.34.1, s. c.. The opposing texts predicate hatred of God of some persons. An instance suffices against the unrestricted impossibility claim. -/
theorem the_psalm_and_john_supply_a_counterexample_to_the_unqualified_claim_that_no_one_hates_god
    {P : Type}
    (describedAsHatingGod canHateGod : P → Prop)
    (person : P)
    (scripture : describedAsHatingGod person)
    (actuality : ∀ p, describedAsHatingGod p → canHateGod p) :
    ¬ (∀ p, ¬ canHateGod p) := fun h => h person (actuality person scripture)

/-- II-II.34.1, ad 1. The reply restricts the Dionysian argument to those who see the divine essence and thus have goodness itself for their object. -/
theorem vision_of_goodness_in_itself_excludes_hatred_under_that_very_description
    {P : Type}
    (seesEssence seesGoodnessAsGood hatesUnderThatDescription : P → Prop)
    (identityOfGoodness : ∀ p, seesEssence p → seesGoodnessAsGood p)
    (formalObject : ∀ p, seesGoodnessAsGood p → ¬ hatesUnderThatDescription p) :
    ∀ p, seesEssence p → ¬ hatesUnderThatDescription p := fun p vision => formalObject p (identityOfGoodness p vision)

/-- II-II.34.1, ad 2. Aquinas restricts the argument to God as cause of naturally loved effects, including knowledge of truth. It makes no comparison involving a disordered will’s aversion to a prohibition. -/
theorem natural_love_of_knowing_truth_distinguishes_the_effects_considered_in_the_argument_from_ezra
    {P E : Type}
    (naturallyLoved hatesGodAsSource : P → E → Prop)
    (knowledgeOfTruth : E)
    (naturalGood : ∀ p, naturallyLoved p knowledgeOfTruth)
    (respectOfEffect : ∀ p e, naturallyLoved p e → ¬ hatesGodAsSource p e) :
    ∀ p, ¬ hatesGodAsSource p knowledgeOfTruth := fun p => respectOfEffect p knowledgeOfTruth (naturalGood p)

/-- II-II.34.1, ad 3. The reply interprets conversion to God through the order of being and likeness to the first principle, specifying the scope of the objector’s premise. -/
theorem the_tendency_toward_divine_likeness_in_being_belongs_to_each_existing_creature
    {X : Type}
    (existsAsCreature derivesBeing tendsToLikeness : X → Prop)
    (principle : ∀ x, existsAsCreature x → derivesBeing x)
    (imitation : ∀ x, derivesBeing x → tendsToLikeness x) :
    ∀ x, existsAsCreature x → tendsToLikeness x := fun x h => imitation x (principle x h)

/-- II-II.34.2, arg. 1. Matthew 12 supplies the objection’s judgment of gravity. The negative inference relies on treating absence from the list of species as excluding the general feature. -/
theorem the_objection_from_the_sins_against_the_spirit_needs_the_list_of_specific_names_to_exhaust_every_greatest_fault
    {F : Type}
    (itemized greatest : F → Prop)
    (hatred : F)
    (absence : ¬ itemized hatred)
    (listAssumption : ∀ f, greatest f → itemized f) :
    ¬ greatest hatred := fun h => absence (listAssumption hatred h)

/-- II-II.34.2, arg. 2. The objector contrasts an unbeliever’s knowledge with that of a believer who hates God and treats intellectual distance as the measure of fault. -/
theorem the_objection_measures_culpable_distance_from_god_by_the_distance_of_intellectual_knowledge
    {P : Type}
    (furtherInKnowledge graverFault : P → P → Prop)
    (unbeliever believer : P)
    (comparison : furtherInKnowledge unbeliever believer)
    (measure : ∀ p q, furtherInKnowledge p q → graverFault p q) :
    graverFault unbeliever believer := measure unbeliever believer comparison

/-- II-II.34.2, arg. 3. The objection treats dislike of a painful consequence as the whole of the aversion under discussion and transfers its lower rank. -/
theorem disliking_a_penalty_and_hating_its_author_receive_the_same_rank_only_on_a_further_assumption
    {A R : Type}
    (gravity : A → R)
    (maximal : R → Prop)
    (penaltyAversion divineHatred : A)
    (identification : gravity divineHatred = gravity penaltyAversion)
    (penalty : ¬ maximal (gravity penaltyAversion)) :
    ¬ maximal (gravity divineHatred) := fun h => penalty (identification ▸ h)

/-- II-II.34.2, s. c.. The opposing argument identifies divine love as the highest human good and adds a rule about the opposite of what is best. -/
theorem a_maximum_of_goodness_gives_the_maximum_opposed_fault_under_the_aristotelian_polarity_principle
    {A : Type}
    (best worst : A → Prop)
    (opposite : A → A)
    (love hatred : A)
    (divineLove : best love)
    (polarity : ∀ a, best a → worst (opposite a))
    (contrast : opposite love = hatred) :
    worst hatred := contrast ▸ polarity love divineLove

/-- II-II.34.2, ad 1. Aquinas interprets Gregory’s comparison of deliberate hatred and failure to act by taking deliberate aversion as present in every species under this description. -/
theorem a_feature_common_to_all_special_offenses_can_underlie_each_without_being_an_additional_listed_species
    {F : Type}
    (listedSpecies deliberateAversion sharesFeature : F → Prop)
    (one : F)
    (specific : listedSpecies one)
    (deliberation : ∀ f, listedSpecies f → deliberateAversion f)
    (common : ∀ f, deliberateAversion f → sharesFeature f) :
    ∀ f, listedSpecies f → sharesFeature f ∧ sharesFeature one := fun f h => ⟨common f (deliberation f h), common one (deliberation one specific)⟩

/-- II-II.34.2, ad 2. Aquinas conditions culpable unbelief on voluntariness and speaks of aversion to truth proposed. Reusing the earlier case before proclamation isolates why lack of knowledge alone fails to establish the comparison. -/
theorem bare_absence_of_faith_is_insufficient_for_the_voluntary_rejection_assumed_in_the_gravity_comparison
    {P : Type}
    (heard lacksFaith resists : P → Prop)
    (person : P)
    (noProposal : ¬ heard person)
    (absence : lacksFaith person)
    (resistance : ∀ p, resists p → heard p) :
    lacksFaith person ∧ ¬ resists person := Aquinas.FaithUnbelief.absence_before_preaching_does_not_imply_refusal heard lacksFaith resists person noProposal absence resistance

/-- II-II.34.2, ad 3. Aquinas cites Augustine on enduring rather than loving penalties and distinguishes the one who bears punishment with reverence from one who hates justice itself. -/
theorem dislike_of_a_painful_penalty_can_coexist_with_reverence_for_divine_justice
    {P : Type}
    (dislikesPain reveresJustice hatesJustice : P → Prop)
    (person : P)
    (penalty : dislikesPain person)
    (reverence : reveresJustice person)
    (opposition : ∀ p, reveresJustice p → ¬ hatesJustice p) :
    ∃ p, dislikesPain p ∧ ¬ hatesJustice p := ⟨person, penalty, opposition person reverence⟩

/-- II-II.34.3, arg. 1. The objector reads Luke 14 about relatives alongside Proverbs 8 on the uprightness of divine commands and treats the mentioned hatred as unqualified. -/
theorem the_objection_from_luke_requires_identifying_the_hatred_mentioned_with_hatred_of_the_relatives_nature
    {A : Type}
    (prescribed sinful unqualifiedHatred : A → Prop)
    (response : A)
    (luke : prescribed response)
    (identification : unqualifiedHatred response)
    (proverbs : ∀ a, prescribed a → ¬ sinful a) :
    ∃ a, unqualifiedHatred a ∧ ¬ sinful a := ⟨response, identification, proverbs response luke⟩

/-- II-II.34.3, arg. 2. The objector interprets the reference to detractors in Romans 1 and invokes imitation of God as a justification of hatred under the transferred description. -/
theorem the_objection_from_romans_takes_the_object_of_divine_disapproval_to_be_the_person_without_qualification
    {A : Type}
    (imitatesDivineJudgment unqualifiedHatred sinful : A → Prop)
    (response : A)
    (imitation : imitatesDivineJudgment response)
    (unrestrictedReading : unqualifiedHatred response)
    (norm : ∀ a, imitatesDivineJudgment a → ¬ sinful a) :
    ∃ a, unqualifiedHatred a ∧ ¬ sinful a := ⟨response, unrestrictedReading, norm response imitation⟩

/-- II-II.34.3, arg. 3. The objector draws on Damascene and the natural aversion to what is contrary, applying it to an enemy as such. -/
theorem the_natural_recoil_argument_depends_on_taking_the_enemys_person_as_the_contrary_of_the_agents_good
    {P : Type}
    (treatedAsContrary naturalAversion sinfulAversion : P → Prop)
    (enemy : P)
    (hostility : treatedAsContrary enemy)
    (recoil : ∀ p, treatedAsContrary p → naturalAversion p)
    (reading : ∀ p, naturalAversion p → ¬ sinfulAversion p) :
    ¬ sinfulAversion enemy := reading enemy (recoil enemy hostility)

/-- II-II.34.3, s. c.. The opposing authority in First John 2 says that one who hates a brother is in darkness. The interpretation assigns a spiritual sense to the darkness. -/
theorem first_johns_image_of_darkness_is_read_as_a_judgment_on_unqualified_hatred_of_a_brother
    {P : Type}
    (hatesBrother inDarkness sins : P → Prop)
    (john : ∀ p, hatesBrother p → inDarkness p)
    (spiritualReading : ∀ p, inDarkness p → sins p) :
    ∀ p, hatesBrother p → sins p := fun p h => spiritualReading p (john p h)

/-- II-II.34.3, ad 1. Aquinas places Exodus 20 alongside Luke 14. He distinguishes the natural bond from an impediment to divine justice so that the commands have different objects. -/
theorem honoring_a_parent_in_virtue_of_origin_can_coexist_with_opposing_an_obstacle_to_discipleship
    {R : Type}
    (opposes : R → Prop)
    (obstacle kinship : R)
    (luke : opposes obstacle)
    (exodus : ¬ opposes kinship) :
    obstacle ≠ kinship := Aquinas.PersonalParticipationAndNearnessDisputed.opposing_the_obstacle_in_a_relative_does_not_entail_rejecting_the_kinship_itself opposes obstacle kinship luke exodus

/-- II-II.34.3, ad 2. Aquinas reads Romans as disapproval of the fault. The prior argument about nature and fault supplies the distinction needed for imitation. -/
theorem opposition_to_a_detractors_fault_can_coexist_with_willing_the_persons_participation_in_good
    {P F : Type}
    (capable willsBeatitude : P → Prop)
    (impedes opposes : F → P → Prop)
    (person : P)
    (fault : F)
    (nature : capable person)
    (harm : impedes fault person)
    (love : ∀ p, capable p → willsBeatitude p)
    (remedy : ∀ f p, impedes f p → willsBeatitude p → opposes f p) :
    willsBeatitude person ∧ opposes fault person := Aquinas.CharityAndHatred.opposing_a_neighbors_fault_can_be_consistent_with_loving_the_person capable willsBeatitude impedes opposes person fault nature harm love remedy

/-- II-II.34.3, ad 3. The reply identifies hostility as contrary to us under a description relative to the fault, while the goods received from God remain grounds for charity. -/
theorem opposing_enmity_does_not_remove_the_enemys_shared_created_good
    {P F : Type}
    (createdGood owedLove : P → Prop)
    (hostility opposesFault : F → P → Prop)
    (enemy : P)
    (enmity : F)
    (nature : createdGood enemy)
    (act : hostility enmity enemy)
    (charity : ∀ p, createdGood p → owedLove p)
    (rejection : ∀ f p, hostility f p → opposesFault f p) :
    owedLove enemy ∧ opposesFault enmity enemy := ⟨charity enemy nature, rejection enmity enemy act⟩

end Aquinas.HatredAndTheDescriptionOfItsObjectDisputed
