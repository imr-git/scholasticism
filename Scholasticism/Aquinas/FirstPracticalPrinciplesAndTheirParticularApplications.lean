import Scholasticism.Aquinas.TheUseOfKnowledgeAndTheGroundsOfResponsibilityUnderPassion
import Scholasticism.Aquinas.TwoWaysOfBeingPresentToABodilyPlace
import Scholasticism.Aquinas.ConscienceAsTestimonyDirectionAndJudgmentAfterAnAct
import Scholasticism.Aquinas.CommonMoralPrinciplesExceptionalCasesAndRenewalOfJudgment

namespace Aquinas.FirstPracticalPrinciplesAndTheirParticularApplications

/-- I-II.94.1, arg. 2. The running attribution to Basil differs from the Leonine marginal referral to John of Damascus. Orthodox Faith IV.22 describes conscience assenting to the divine law despite contrary action. Calling it the law of the mind in that role does not imply that every approved precept is successfully observed. -/
theorem the_law_of_the_mind_that_assents_in_the_damascene_can_be_named_without_supposing_the_approved_precept_is_always_followed
    {E : Type}
    (rule : E)
    (approves follows opposedAction callsLawOfMind : E → Prop)
    (conscience : approves rule)
    (struggle : opposedAction rule)
    (opposition : ∀ x, opposedAction x → ¬ follows x)
    (designation : ∀ x, approves x → callsLawOfMind x) :
    (callsLawOfMind rule ∧ approves rule ∧ ¬ follows rule) ∧ ¬ (∀ x, callsLawOfMind x → follows x) := by
  have h := Aquinas.Prima.the_law_of_the_mind_can_agree_with_a_precept_even_when_the_person_acts_against_it E rule approves follows opposedAction conscience struggle opposition
  exact ⟨⟨designation _ h.1.1,h.1⟩,fun all => h.1.2 (all _ (designation _ h.1.1))⟩

/-- I-II.94.1, s. c.. Augustine first illustrates the presence of patience before Job’s trial and then the persistence of temperance when Timothy takes the drink allowed in 1 Timothy 5:23. The two examples distinguish the manifestation of an existing virtue from its first acquisition and possession from a uniform outward exercise. -/
theorem the_moderate_drink_allowed_to_timothy_can_leave_the_capacity_for_abstinence_intact_and_jobs_trial_can_manifest_a_virtue_already_present
    {T : Type}
    (earlier trial allowance : T)
    (patient manifeste abstains ableToAbstain : T → Prop)
    (priorPatience : patient earlier ∧ ¬ manifeste earlier)
    (tested : patient trial ∧ manifeste trial)
    (medicinal : ¬ abstains allowance)
    (preserves : ableToAbstain allowance) :
    (patient earlier ∧ patient trial ∧ earlier ≠ trial) ∧ (ableToAbstain allowance ∧ ¬ abstains allowance) ∧ ¬ (∀ t, patient t → manifeste t) := by
  exact ⟨⟨priorPatience.1,tested.1,fun e => priorPatience.2 (e.symm ▸ tested.2)⟩,⟨preserves,medicinal⟩,fun all => priorPatience.2 (all _ priorPatience.1)⟩

/-- I-II.94.1, co.. A grammatically competent speaker can produce more than one fitting sentence with the same disposition. Distinct products then refute an identification of every sentence made with the one habit by which it is made. Aquinas applies this difference to a precept and the habit of principles. -/
theorem the_product_of_speaking_grammatically_can_be_correct_even_though_it_is_not_the_speakers_habit_that_produces_it
    {E : Type}
    (grammar first second : E)
    (producedBy : E → E → Prop)
    (correct : E → Prop)
    (acts : producedBy first grammar ∧ producedBy second grammar)
    (distinct : first ≠ second)
    (fitted : ∀ x, producedBy x grammar → correct x) :
    (correct first ∧ correct second) ∧ ¬ (∀ x, producedBy x grammar → x = grammar) := by
  exact ⟨⟨fitted _ acts.1,fitted _ acts.2⟩,fun all => distinct ((all _ acts.1).trans (all _ acts.2).symm)⟩

/-- I-II.94.2, co.. Boethius’s proposition about the incorporeal and place is restricted to circumscription both in the Summa and in Aquinas’s commentary. The earlier Prima result supplies a subject present by power though not dimensionally measured. Understanding that distinction can make the predicate evident to the expert while the beginner lacks the relevant terms. -/
theorem boethiuss_learned_example_restricts_angelic_presence_by_dimensions_while_allowing_the_application_of_power_at_a_place
    {P L : Type}
    (angel body : P)
    (place : L)
    (acts present measured : P → L → Prop)
    (extended : P → Prop)
    (learned novice : P)
    (understands : P → Prop)
    (office : acts angel place)
    (application : ∀ x p, acts x p → present x p)
    (measure : ∀ x p, measured x p → extended x)
    (spirit : ¬ extended angel)
    (occupant : present body place ∧ measured body place)
    (cognition : understands learned ∧ ¬ understands novice) :
    (present angel place ∧ ¬ measured angel place) ∧ (learned ≠ novice ∧ ¬ (∀ x, present x place → measured x place)) := by
  have h := Aquinas.Prima.the_contact_of_an_extended_body_and_the_reach_of_an_angelic_power_do_not_supply_the_same_measure P L angel body place acts present measured extended office application measure spirit occupant
  exact ⟨h.1,fun eq => cognition.2 (eq ▸ cognition.1),h.2.2⟩

/-- I-II.94.2, co.. Aquinas orders the goods according to what humans share with all substances, with animals and in what belongs to rational nature. Ulpian’s Digest 1.1.1.3 supplies animal companionship and the upbringing of offspring. It gives no reason to put every rationally recognized human good in that second class. -/
theorem the_three_orders_of_inclination_include_life_and_the_education_of_children_while_the_inquiry_about_god_and_the_order_of_life_together_are_properly_rational
    {G : Type}
    (life upbringing truth society : G)
    (substantial animal rational recognized pursue : G → Prop)
    (first : substantial life)
    (second : animal upbringing)
    (third : rational truth ∧ rational society)
    (levels : ∀ g, substantial g ∨ animal g ∨ rational g → recognized g)
    (practical : ∀ g, recognized g → pursue g)
    (limit : ¬ animal truth) :
    (pursue life ∧ pursue upbringing ∧ pursue truth ∧ pursue society) ∧ ¬ (∀ g, pursue g → animal g) := by
  have t := practical _ (levels _ (Or.inr (Or.inr third.1)))
  exact ⟨⟨practical _ (levels _ (Or.inl first)),practical _ (levels _ (Or.inr (Or.inl second))),t,practical _ (levels _ (Or.inr (Or.inr third.2)))⟩,fun all => limit (all _ t)⟩

/-- I-II.94.2, co.. Boethius gives subtraction of equals from equals. The Summa gives comparison with the same equal and the whole with its part. The common arithmetical features are illustrated for numbers by substituting equals and then keeping the novice’s incomplete understanding of an incorporeal nature separate. -/
theorem a_common_sense_of_equality_can_cover_transitivity_and_subtraction_without_every_learner_grasping_the_technical_meaning_of_incorporeality
    {P : Type}
    (novice : P)
    (understandsEquality understandsIncorporeal : P → Prop)
    (x y z k : Nat)
    (equalX : x = z)
    (equalY : y = z)
    (knowledge : understandsEquality novice ∧ ¬ understandsIncorporeal novice) :
    (x = y ∧ x - k = y - k) ∧ ¬ (∀ p, understandsEquality p → understandsIncorporeal p) := by
  have h := equalX.trans equalY.symm
  exact ⟨⟨h,congrArg (fun n => n - k) h⟩,fun all => knowledge.2 (all _ knowledge.1)⟩

/-- I-II.94.2, ad 2. The objection counts appetites by their faculties. The reply qualifies the inclusion by rational regulation. Distinct desires can both arise in the same part of the person without supplying two prescriptions merely by arising there. -/
theorem sharing_one_root_of_practical_judgment_does_not_make_an_unregulated_urge_equivalent_to_a_good_which_reason_recognizes
    {G : Type}
    (fitting excessive : G)
    (arises regulated included : G → Prop)
    (desires : arises fitting ∧ arises excessive)
    (direction : regulated fitting ∧ ¬ regulated excessive)
    (precepts : ∀ g, arises g → (included g ↔ regulated g)) :
    (included fitting ∧ ¬ included excessive) ∧ fitting ≠ excessive ∧ ¬ (∀ g, arises g → included g) := by
  have good := (precepts _ desires.1).2 direction.1
  have no := fun h => direction.2 ((precepts _ desires.2).1 h)
  exact ⟨⟨good,no⟩,fun e => direction.2 (e ▸ direction.1),fun all => no (all _ desires.2)⟩

/-- I-II.94.3, s. c.. Orthodox Faith III.14 proceeds from Christ’s natural willing to a comparison with steel. Removing acquired rust makes an existing brightness apparent. John likewise distinguishes the natural endowment common to persons from the different measure in which they employ it. -/
theorem johns_example_of_the_brightness_of_steel_allows_equal_natural_endowment_with_different_degrees_of_manifest_exercise
    {S T : Type}
    (steel : S)
    (first after : T)
    (brightByNature obscured shines : S → T → Prop)
    (given useOf : T → Nat)
    (steelNature : ∀ t, brightByNature steel t)
    (rust : obscured steel first ∧ ¬ obscured steel after)
    (manifests : ∀ t, shines steel t ↔ brightByNature steel t ∧ ¬ obscured steel t)
    (endowment : given first = given after)
    (exercise : useOf first ≠ useOf after) :
    (¬ shines steel first ∧ shines steel after) ∧ (given first = given after ∧ useOf first ≠ useOf after) ∧ ¬ (∀ x y, given x = given y → useOf x = useOf y) := by
  exact ⟨⟨fun h => ((manifests _).1 h).2 rust.1,(manifests _).2 ⟨steelNature _,rust.2⟩⟩,⟨endowment,exercise⟩,fun all => exercise (all _ _ endowment)⟩

/-- I-II.94.4, arg. 1. Romans 10:16 cites Isaiah 53:1 about belief of the report. Verses 17–18 ask about hearing. The difference between hearing and heeding blocks the inference that everyone who disobeys lacks access to an independently known norm. -/
theorem hearing_the_good_news_without_heeding_it_in_romans_does_not_show_that_every_hearer_lacks_a_naturally_known_norm
    {P : Type}
    (hearer : P)
    (heard heeded recognizes : P → Prop)
    (report : heard hearer)
    (resistance : ¬ heeded hearer)
    (commonNorm : ∀ p, recognizes p) :
    (heard hearer ∧ ¬ heeded hearer ∧ recognizes hearer) ∧ ¬ (∀ p, heard p → heeded p) ∧ ¬ (∀ p, recognizes p → heeded p) := by
  exact ⟨⟨report,resistance,commonNorm _⟩,fun all => resistance (all _ report),fun all => resistance (all _ (commonNorm _))⟩

/-- I-II.94.4, co.. The geometrical conclusion is taken as true irrespective of who recognizes it. A harmful return can instead be a genuine exception to the usual practical verdict. Comparing the two cases distinguishes failure of recognition from variation in what ought to be done. -/
theorem different_knowledge_of_a_triangles_angle_sum_and_different_verdicts_on_returning_a_deposit_are_two_distinct_kinds_of_variation
    {P C : Type}
    (geometer novice : P)
    (usual harmfulCase : C)
    (knowsAngleSum : P → Prop)
    (deposit harmful due underReason : C → Prop)
    (knowledge : knowsAngleSum geometer ∧ ¬ knowsAngleSum novice)
    (ordinary : deposit usual ∧ due usual)
    (danger : deposit harmfulCase ∧ harmful harmfulCase)
    (measure : ∀ c, harmful c → ¬ due c)
    (commonRule : ∀ c, underReason c) :
    (geometer ≠ novice ∧ (∃ p, ¬ knowsAngleSum p)) ∧ (due usual ∧ ¬ due harmfulCase ∧ underReason harmfulCase) ∧ ¬ (∀ c, deposit c → due c) := by
  have rules := Aquinas.CommonMoralPrinciplesExceptionalCasesAndRenewalOfJudgment.an_exception_to_the_ordinary_rule_of_returning_a_deposit_leaves_the_requirement_of_rational_action_in_force harmfulCase deposit harmful due underReason danger.1 danger.2 measure commonRule
  exact ⟨⟨fun e => knowledge.2 (e ▸ knowledge.1),⟨novice,knowledge.2⟩⟩,⟨ordinary.2,measure _ danger.2,rules.1⟩,rules.2⟩

/-- I-II.94.4, ad 2. Ethics V.7 uses training to use both hands as an example of change compatible with a natural predominance in ordinary cases. It challenges an inference from a natural standard to the impossibility of a qualified exception. -/
theorem aristotles_right_hand_example_distinguishes_a_natural_preponderance_from_the_impossibility_of_acquiring_equal_use
    {T : Type}
    (before trained : T)
    (rightSkill leftSkill : T → Nat)
    (initial : leftSkill before < rightSkill before)
    (equalAfter : leftSkill trained = rightSkill trained) :
    (leftSkill before ≠ rightSkill before ∧ leftSkill trained = rightSkill trained) ∧ before ≠ trained ∧ ¬ (∀ t, leftSkill t < rightSkill t) := by
  have unequal := Nat.ne_of_lt initial
  exact ⟨⟨unequal,equalAfter⟩,fun e => unequal (e.symm ▸ equalAfter),fun all => (Nat.ne_of_lt (all trained)) equalAfter⟩

/-- I-II.94.5, arg. 1. The Rusch gloss first takes the law of life as natural, then as written for the correction of conduct and restoration of natural law. Rabanus also gives both alternatives. The shared ends of love of God and neighbor do not identify the two laws or entail that the common object of love is annulled by the second reading. -/
theorem the_two_glosses_on_sirachs_law_of_life_share_the_ends_of_love_while_the_written_law_has_a_distinct_corrective_office
    {L : Type}
    (natural written : L)
    (directsGod directsNeighbor correctsConduct restores : L → Prop)
    (ends : directsGod natural ∧ directsNeighbor natural)
    (sharedPurpose : ∀ p, p = written → (directsGod p ↔ directsGod natural) ∧ (directsNeighbor p ↔ directsNeighbor natural))
    (office : correctsConduct written ∧ restores written)
    (prior : ¬ restores natural) :
    (directsGod written ∧ directsNeighbor written ∧ correctsConduct written) ∧ written ≠ natural ∧ ¬ (∀ p, directsGod p → restores p) := by
  have h := sharedPurpose written rfl
  exact ⟨⟨h.1.2 ends.1,h.2.2 ends.2,office.1⟩,fun eq => prior (eq ▸ office.2),fun all => prior (all _ ends.1)⟩

/-- I-II.94.5, ad 2. Hosea 1:2–3 presents taking a wife and names Gomer. In Aquinas’s account adultery presupposes a wife already assigned to another under the governing marital rule. The narrative’s description of her situation establishes no such independent claim about a prior spouse. -/
theorem hoseas_taking_of_gomer_as_wife_is_distinguished_from_a_case_in_which_the_woman_is_already_anothers_wife
    {P : Type}
    (gomer other : P)
    (takenAsWife alreadyAnother adultery : P → Prop)
    (marriage : takenAsWife gomer)
    (reading : ¬ alreadyAnother gomer)
    (priorBond : alreadyAnother other)
    (definition : ∀ p, adultery p → alreadyAnother p) :
    (takenAsWife gomer ∧ ¬ adultery gomer) ∧ gomer ≠ other ∧ ¬ (∀ p, takenAsWife p → adultery p) := by
  have no := fun h => reading (definition _ h)
  exact ⟨⟨marriage,no⟩,fun e => reading (e.symm ▸ priorBond),fun all => no (all _ marriage)⟩

/-- I-II.94.5, ad 3. Isidore V.4 includes common possession, common liberty, and acquisition of things taken from the natural world. Aquinas distinguishes a prior absence of division from a prohibition on later assignment. An acquired garment makes the temporal difference testable without elevating every enacted allocation into a natural requirement. -/
theorem an_initial_absence_of_private_assignment_can_be_preserved_as_a_historical_claim_when_particular_goods_are_subsequently_assigned
    {T G : Type}
    (first later : T)
    (garment : G)
    (assigned : T → G → Prop)
    (forbids : G → Prop)
    (noFirst : ∀ g, ¬ assigned first g)
    (laterAssignment : assigned later garment)
    (permitted : ¬ forbids garment) :
    (¬ assigned first garment ∧ assigned later garment ∧ first ≠ later) ∧ ¬ (∀ g, (¬ assigned first g) → forbids g) := by
  exact ⟨⟨noFirst _,laterAssignment,fun eq => noFirst _ (eq.symm ▸ laterAssignment)⟩,fun all => permitted (all _ (noFirst _))⟩

/-- I-II.94.6, co.. Aquinas explicitly refers back to his discussion of passion. I–II.77.2 distinguished the continent and incontinent person with the same two available rules. Applying the principle about reason or the competing consideration of pleasure gives opposed particular acts without erasing the former rule. -/
theorem a_retained_practical_principle_can_be_available_to_two_people_while_passion_obstructs_its_application_in_one
    {P R : Type}
    (continent yielding : P)
    (reason pleasure : R)
    (held applies : P → R → Prop)
    (acts : P → Prop)
    (available : ∀ p, held p reason ∧ held p pleasure)
    (first : applies continent reason)
    (second : applies yielding pleasure)
    (avoid : ∀ p, applies p reason → ¬ acts p)
    (pursue : ∀ p, applies p pleasure → acts p) :
    (held yielding reason ∧ acts yielding ∧ ¬ applies yielding reason) ∧ (held continent reason ∧ ¬ acts continent) ∧ ¬ (∀ p, held p reason → applies p reason) := by
  have cases := Aquinas.TheUseOfKnowledgeAndTheGroundsOfResponsibilityUnderPassion.the_continent_and_incontinent_agents_can_have_the_same_two_available_rules_while_applying_different_ones_in_their_contrary_choices continent yielding reason pleasure held applies acts available first second avoid pursue
  have no := fun h => (avoid yielding h) cases.2.1.2
  exact ⟨⟨cases.2.1.1.1,cases.2.1.2,no⟩,⟨cases.1.1.1,cases.1.2⟩,fun all => no (all _ cases.2.1.1.1)⟩

/-- I-II.94.2, co.. Aquinas proceeds from an agent acting for an end under an aspect of good to the precept about doing and pursuing good and avoiding evil. Recognition of a human good supplies the link to the subordinate precept. A counterexample distinguishes the bare fact of desire from that normative judgment. -/
theorem the_first_practical_precept_does_not_make_everything_someone_desires_an_action_that_should_be_pursued
    {G : Type}
    (trueGood apparentGood : G)
    (wanted perceivedAsGood recognized avoid pursue : G → Prop)
    (desires : wanted trueGood ∧ wanted apparentGood)
    (aspect : ∀ g, wanted g → perceivedAsGood g)
    (reason : recognized trueGood ∧ avoid apparentGood)
    (ought : ∀ g, recognized g → pursue g)
    (contrary : ∀ g, avoid g → ¬ pursue g) :
    (perceivedAsGood trueGood ∧ pursue trueGood) ∧ (perceivedAsGood apparentGood ∧ ¬ pursue apparentGood) ∧ ¬ (∀ g, perceivedAsGood g → pursue g) := by
  have no := contrary _ reason.2
  exact ⟨⟨aspect _ desires.1,ought _ reason.1⟩,⟨aspect _ desires.2,no⟩,fun all => no (all _ (aspect _ desires.2))⟩

/-- I-II.94.4, co.. The Latin gives caution and manner of return while an apparatus reading has matter in place of manner. Aquinas’s further argument relies on conditions susceptible to failure independently, not merely on writing more words. The model exhibits two different failures of the conjunction as well as a case satisfying both. -/
theorem two_independent_requirements_on_the_return_of_a_deposit_can_each_fail_where_the_other_is_satisfied
    {C : Type}
    (noCaution wrongManner ordinary : C)
    (safe manner : C → Prop)
    (first : ¬ safe noCaution ∧ manner noCaution)
    (second : safe wrongManner ∧ ¬ manner wrongManner)
    (fullCase : safe ordinary ∧ manner ordinary) :
    (¬ (safe noCaution ∧ manner noCaution) ∧ ¬ (safe wrongManner ∧ manner wrongManner)) ∧ noCaution ≠ wrongManner ∧ (∃ c, safe c ∧ manner c) := by
  exact ⟨⟨fun both => first.1 both.1,fun both => second.2 both.2⟩,fun eq => first.1 (eq.symm ▸ second.1),⟨ordinary,fullCase⟩⟩

/-- I-II.94.6, s. c.. Confessions II.4.9 presents the law addressed to God and the law written in hearts together, followed by the thief’s own reaction. The running Summa combines the two clauses. Its manuscripts omit the possessive according to the Leonine apparatus. Under either attestation of an inward prohibition the thief’s willingness to break it is compatible with recognition. -/
theorem augustines_two_descriptions_of_the_law_condemning_the_theft_support_the_known_prohibition_even_when_the_possessive_is_omitted
    {W A : Type}
    (full abridged : W)
    (theft : A)
    (namesDivine namesInward : W → Prop)
    (condemns : W → A → Prop)
    (committed disapproved : A → Prop)
    (fuller : namesDivine full ∧ namesInward full)
    (shorter : namesInward abridged)
    (witness : ∀ w, namesInward w → condemns w theft)
    (deed : committed theft)
    (acknowledgment : disapproved theft) :
    (condemns full theft ∧ condemns abridged theft) ∧ (committed theft ∧ disapproved theft) ∧ ¬ (∀ a, committed a → ¬ disapproved a) := by
  exact ⟨⟨witness _ fuller.2,witness _ shorter⟩,⟨deed,acknowledgment⟩,fun all => all _ deed acknowledgment⟩

/-- I-II.94.5, co.. The distinction between adding and subtracting does not exhaust the central argument. A particular exception to a secondary norm is established without subtracting the governing first principle. The argument about entrusted goods in the preceding article furnishes the exceptional case. -/
theorem the_exception_that_defeats_unqualified_restitution_does_not_remove_the_common_practical_principle_even_in_that_exception
    {C : Type}
    (ordinary impeded : C)
    (deposit harmful due underReason : C → Prop)
    (commonRule : ∀ c, underReason c)
    (ordinaryCase : deposit ordinary ∧ due ordinary)
    (rareCase : deposit impeded ∧ harmful impeded)
    (qualification : ∀ c, harmful c → ¬ due c) :
    (underReason ordinary ∧ underReason impeded) ∧ (due ordinary ∧ ¬ due impeded) ∧ ¬ (∀ c, deposit c → due c) := by
  have h := Aquinas.CommonMoralPrinciplesExceptionalCasesAndRenewalOfJudgment.an_exception_to_the_ordinary_rule_of_returning_a_deposit_leaves_the_requirement_of_rational_action_in_force impeded deposit harmful due underReason rareCase.1 rareCase.2 qualification commonRule
  exact ⟨⟨commonRule _,h.1⟩,⟨ordinaryCase.2,qualification _ rareCase.2⟩,h.2⟩

end Aquinas.FirstPracticalPrinciplesAndTheirParticularApplications
