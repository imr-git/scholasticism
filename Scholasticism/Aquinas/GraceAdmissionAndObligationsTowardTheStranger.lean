import Scholasticism.Aquinas.JudicialTestimonyResponsibilityAndTheInquiryOfTheElders

namespace Aquinas.GraceAdmissionAndObligationsTowardTheStranger

/-- I-II.105.3, arg. 1. Acts 10:34–35 supplies the religious premise; the objection applies it to exclusion from the assembly in Deuteronomy 23. The identification of two kinds of admission is at issue. -/
theorem peters_recognition_of_righteousness_in_every_nation_conflicts_with_any_exclusion_identifying_eligibility_for_grace_with_civil_admission
    {P : Type}
    (stranger : P)
    (fearsGod actsJustly accepted excludedFromCouncil : P → Prop)
    (person : fearsGod stranger ∧ actsJustly stranger)
    (peter : ∀ p, fearsGod p → actsJustly p → accepted p)
    (temporal : excludedFromCouncil stranger) :
    (accepted stranger ∧ excludedFromCouncil stranger) ∧ ¬ (∀ p, accepted p → ¬ excludedFromCouncil p) := by
  have a := peter stranger person.1 person.2
  exact ⟨⟨a,temporal⟩,fun all => all stranger a temporal⟩

/-- I-II.105.3, ad 1. The reply identifies a dispensation for virtue in Judith 14 and Ruth 3, then allows a rule restricted to men as a second reading of Ruth. The difference between the cases prevents the latter interpretation alone from accounting for both. -/
theorem an_individual_dispensation_and_a_rule_limited_to_men_agree_about_ruth_but_only_the_dispensation_can_apply_to_achior
    {P : Type}
    (ruth achior : P)
    (woman admitted dispensed eligibleBySexRule : P → Prop)
    (people : woman ruth ∧ ¬ woman achior)
    (cases : dispensed ruth ∧ dispensed achior)
    (abrogation : ∀ p, dispensed p → admitted p)
    (limitation : ∀ p, eligibleBySexRule p ↔ woman p) :
    (admitted ruth ∧ eligibleBySexRule ruth) ∧ (admitted achior ∧ ¬ eligibleBySexRule achior) ∧ ¬ (∀ p, admitted p → eligibleBySexRule p) := by
  have r := abrogation ruth cases.1
  have a := abrogation achior cases.2
  have n := fun (h : eligibleBySexRule achior) => people.2 ((limitation achior).1 h)
  exact ⟨⟨r,(limitation ruth).2 people.1⟩,⟨a,n⟩,fun all => n (all achior a)⟩

/-- I-II.105.3, arg. 2. The objection invokes the involuntariness of bodily and birth conditions. The procedural question about membership does not alter the argument about personal fault. -/
theorem the_principle_that_an_uncontrolled_condition_cannot_be_a_personal_fault_prevents_a_desert_based_penalty_for_birth_status
    {P C : Type}
    (person : P)
    (birthCondition : C)
    (hasCondition controls personallyAtFault punishedAsFault : P → C → Prop)
    (fact : hasCondition person birthCondition ∧ ¬ controls person birthCondition)
    (responsibility : ∀ p c, personallyAtFault p c → controls p c)
    (desert : ∀ p c, punishedAsFault p c → personallyAtFault p c) :
    hasCondition person birthCondition ∧ ¬ personallyAtFault person birthCondition ∧ ¬ punishedAsFault person birthCondition := by
  have n := fun (h : personallyAtFault person birthCondition) => fact.2 (responsibility person birthCondition h)
  exact ⟨fact.1,n,fun h => n (desert person birthCondition h)⟩

/-- I-II.105.3, ad 2. The reply uses the distinction between residents and people empowered to deliberate or judge. Isaiah 56 supplies a distinct promise for those who adhere to God. -/
theorem isaiahs_promise_to_the_eunuch_and_the_foreigner_separates_an_inherited_political_exclusion_from_access_to_divine_grace
    {P : Type}
    (eunuch stranger : P)
    (resides deliberativeOffice adheres promiseOfGrace : P → Prop)
    (civic : resides eunuch ∧ ¬ deliberativeOffice eunuch)
    (adherents : adheres eunuch ∧ adheres stranger)
    (isaiah : ∀ p, adheres p → promiseOfGrace p) :
    (resides eunuch ∧ promiseOfGrace eunuch ∧ ¬ deliberativeOffice eunuch) ∧ promiseOfGrace stranger ∧ ¬ (∀ p, promiseOfGrace p → deliberativeOffice p) := by
  have g := isaiah eunuch adherents.1
  exact ⟨⟨civic.1,g,civic.2⟩,isaiah stranger adherents.2,fun all => civic.2 (all eunuch g)⟩

/-- I-II.105.3, arg. 3. Exodus 22 and 23 recall Israel’s own alien residence in Egypt. The objection contrasts the resulting obligation with the permission in Deuteronomy 23. -/
theorem a_prohibition_of_afflicting_strangers_reaches_an_oppressive_loan_on_the_premise_that_its_terms_afflict_the_recipient
    {A : Type}
    (transaction : A)
    (permitted afflicts forbiddenByMercy : A → Prop)
    (deuteronomy : permitted transaction)
    (burden : afflicts transaction)
    (exodus : ∀ a, afflicts a → forbiddenByMercy a) :
    (permitted transaction ∧ forbiddenByMercy transaction) ∧ ¬ (∀ a, permitted a → ¬ forbiddenByMercy a) := by
  have h := exodus transaction burden
  exact ⟨⟨deuteronomy,h⟩,fun all => all transaction deuteronomy h⟩

/-- I-II.105.3, ad 3. The reply distinguishes a permitted loss-bearing practice from the lawgiver’s intended peace with strangers. The distinction is separate from the ethnic generalization Aquinas offers as an explanation. -/
theorem a_loan_tolerated_under_a_concession_and_the_peace_intended_by_the_lawgiver_have_distinct_normative_status
    {A E : Type}
    (loan : A)
    (peace gain : E)
    (tolerated : A → Prop)
    (interestOf : A → E)
    (intendedEnd : E → Prop)
    (concession : tolerated loan)
    (object : interestOf loan = gain)
    (choice : intendedEnd peace ∧ ¬ intendedEnd gain) :
    (tolerated loan ∧ ¬ intendedEnd (interestOf loan)) ∧ (intendedEnd peace ∧ peace ≠ gain) := by
  have n : ¬ intendedEnd (interestOf loan) := by simpa only [object] using choice.2
  exact ⟨⟨concession,n⟩,choice.1,fun eq => choice.2 (eq ▸ choice.1)⟩

/-- I-II.105.3, arg. 4. The objection argues from the greater human kinship and what it demands of love. The rule protecting fruit trees supplies the lesser case. -/
theorem sirachs_priority_of_the_human_neighbor_challenges_an_inference_from_protection_of_trees_to_lower_concern_for_human_life
    {B : Type}
    (tree neighbor : B)
    (closer : B → B → Prop)
    (spared shouldProtect : B → Prop)
    (sirach : closer neighbor tree)
    (deuteronomy : spared tree)
    (priority : ∀ x y, closer x y → spared y → shouldProtect x) :
    shouldProtect neighbor := priority neighbor tree sirach deuteronomy

/-- I-II.105.3, ad 4. Aquinas distinguishes the intended later use of a region from his theological explanation of a particular narrated judgment. The proof addresses the limits of inference from the spared object. -/
theorem the_preservation_of_a_fruit_tree_for_its_use_does_not_by_itself_place_it_above_a_human_being_in_a_comparison_of_dignity
    {B : Type}
    (tree person : B)
    (servesFutureUse spared ranksHigherThanPerson : B → Prop)
    (land : servesFutureUse tree ∧ ¬ ranksHigherThanPerson tree)
    (utility : ∀ x, servesFutureUse x → spared x)
    (distinct : tree ≠ person) :
    (spared tree ∧ tree ≠ person) ∧ ¬ (∀ x, spared x → ranksHigherThanPerson x) := by
  have h := utility tree land.1
  exact ⟨⟨h,distinct⟩,fun all => land.2 (all tree h)⟩

/-- I-II.105.3, arg. 5. The objection adduces the house, vineyard and betrothal. It classifies the goods as private and assumes that an exception abandons a claim that remains due. -/
theorem a_private_good_conflicts_with_a_common_obligation_only_when_the_same_person_is_under_both_claims_in_the_same_circumstances
    {P : Type}
    (householder : P)
    (privateGood commonClaim takesPriority exempt : P → Prop)
    (newHouse : privateGood householder)
    (publicDuty : commonClaim householder)
    (norm : ∀ p, commonClaim p → privateGood p → takesPriority p)
    (unrestricted : ∀ p, takesPriority p → ¬ exempt p) :
    takesPriority householder ∧ ¬ exempt householder := by
  have h := norm householder publicDuty newHouse
  exact ⟨h,unrestricted householder h⟩

/-- I-II.105.3, ad 5. Aquinas appeals to Aristotle Physics II on misfortune when one nearly attains a good. The selected argument concerns the grief of relatives and the humane scope of the special provision. -/
theorem a_good_about_to_be_enjoyed_can_make_its_frustration_a_source_of_particular_grief_to_a_household
    {P G : Type}
    (newlyBetrothed : P)
    (marriage : G)
    (closeTo deprived householdGrief : P → G → Prop)
    (specialHardship : P → Prop)
    (expectation : closeTo newlyBetrothed marriage)
    (loss : deprived newlyBetrothed marriage)
    (aristotle : ∀ p g, closeTo p g → deprived p g → householdGrief p g)
    (consideration : ∀ p g, householdGrief p g → specialHardship p) :
    householdGrief newlyBetrothed marriage ∧ specialHardship newlyBetrothed := by
  have h := aristotle newlyBetrothed marriage expectation loss
  exact ⟨h,consideration newlyBetrothed marriage h⟩

/-- I-II.105.3, arg. 6. A principle against rewarding fault reaches the disputed provision only when its purpose is to reward the very trait under discussion. -/
theorem the_objection_from_fear_and_cowardice_requires_treating_an_exemption_as_a_reward_for_the_trait
    {P : Type}
    (agent : P)
    (culpableFear rewardedForFear exempt : P → Prop)
    (fault : culpableFear agent)
    (justice : ∀ p, culpableFear p → ¬ rewardedForFear p)
    (interpretation : ∀ p, exempt p → rewardedForFear p) :
    ¬ rewardedForFear agent ∧ ¬ exempt agent := by
  have n := justice agent fault
  exact ⟨n,fun h => n (interpretation agent h)⟩

/-- I-II.105.3, ad 6. The reply distinguishes a benefit experienced by an individual from the end of the rule. The deduction is confined to this normative distinction. -/
theorem a_relief_granted_for_the_communitys_sake_does_not_identify_the_recipients_trait_as_deserving_reward
    {P : Type}
    (relieved : P)
    (exempt benefits communityPurpose personalReward : P → Prop)
    (rule : exempt relieved ∧ communityPurpose relieved)
    (result : ∀ p, exempt p → benefits p)
    (intention : ∀ p, communityPurpose p → ¬ personalReward p) :
    (benefits relieved ∧ ¬ personalReward relieved) ∧ ¬ (∀ p, benefits p → personalReward p) := by
  have h := result relieved rule.1
  have n := intention relieved rule.2
  exact ⟨⟨h,n⟩,fun all => n (all relieved h)⟩

/-- I-II.105.3, s. c.. The contrary appeal to Proverbs 8:8 concerns what Wisdom speaks; the application presupposes that the ordinance falls within that scope. -/
theorem calling_wisdoms_words_upright_reaches_a_disputed_rule_for_strangers_through_the_premise_of_its_divine_source
    {R : Type}
    (foreignerRule : R)
    (fromWisdom upright perverse : R → Prop)
    (attribution : fromWisdom foreignerRule)
    (proverbs : ∀ r, fromWisdom r → upright r ∧ ¬ perverse r) :
    upright foreignerRule ∧ ¬ perverse foreignerRule := proverbs foreignerRule attribution

/-- I-II.105.3, co.. The earlier result establishes an obligation of mercy to resident and visitor. Aquinas treats full admission to the civil community as a third relation and gives it historically distinct conditions. -/
theorem a_foreign_resident_can_already_have_a_claim_of_mercy_before_having_a_right_to_deliberate_in_the_polity
    {P : Type}
    (arrival : P)
    (travels resides mercy newlyArrived mayDeliberate : P → Prop)
    (status : resides arrival ∧ newlyArrived arrival)
    (visitor : ∀ p, travels p → mercy p)
    (resident : ∀ p, resides p → mercy p)
    (civil : ∀ p, newlyArrived p → ¬ mayDeliberate p) :
    (mercy arrival ∧ ¬ mayDeliberate arrival) ∧ ¬ (∀ p, mercy p → mayDeliberate p) := by
  have protection := Aquinas.MoralJudicialReasons.mercy_applies_to_passing_and_resident_strangers travels resides mercy arrival (Or.inr status.1) visitor resident
  have later := civil arrival status.2
  exact ⟨⟨protection,later⟩,fun all => later (all arrival protection)⟩

end Aquinas.GraceAdmissionAndObligationsTowardTheStranger
