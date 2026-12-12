import Scholasticism.Aquinas.MoralChangeOfLaw
import Scholasticism.Aquinas.ConscienceJusticeTheRulerAndTheLimitsOfLiteralApplication

namespace Aquinas.ChangingConditionsCustomAndEntrustedDispensation

/-- I-II.97.1, arg. 1. The objection derives stability from natural law. Its additional premise transmits the source’s stability to each legal determination. -/
theorem the_immutability_of_a_source_transfers_to_the_derived_rule_only_on_an_inheritance_premise
    {R : Type}
    (natural civil : R)
    (stable : R → Prop)
    (derived : R → R → Prop)
    (nature : stable natural)
    (origin : derived civil natural)
    (inherited : ∀ r s, derived r s → stable s → stable r) :
    stable civil := inherited civil natural origin nature

/-- I-II.97.1, ad 1. Natural principles can remain constant while the mutable reason which determines details selects different particulars for different cases. The earlier result on civil determinations is applied to successive conditions of a community. -/
theorem a_permanent_principle_can_delimit_two_different_civil_determinations_under_changed_conditions
    {T R : Type}
    (early late : T)
    (ruleAt : T → R)
    (suits : T → R → Prop)
    (primary : Prop)
    (unchanged : primary)
    (particular : suits early (ruleAt early) ∧ suits late (ruleAt late))
    (differs : ruleAt early ≠ ruleAt late) :
    primary ∧ (∃ r, suits early r) ∧ (∃ r, suits late r) ∧ early ≠ late := ⟨unchanged,Aquinas.PracticalJudgmentTheMakingOfStatutesAndTheirClassification.different_civil_determinations_can_fit_different_conditions_under_one_common_requirement early late ruleAt suits particular differs⟩

/-- I-II.97.1, arg. 2. The objection reads Aristotle’s demand for a stable measure as an unlimited temporal condition. -/
theorem absolute_invariance_of_every_measure_would_exclude_revision_of_any_rule_that_measures_actions
    {R T : Type}
    (law : R)
    (earlier later : T)
    (measures : R → Prop)
    (content : R → T → T)
    (standard : measures law)
    (invariance : ∀ r, measures r → ∀ s t, content r s = content r t) :
    content law earlier = content law later := invariance law standard earlier later

/-- I-II.97.1, ad 2. The reply limits the demand for permanence by what the matter permits. The formal case makes the incompatibility explicit through two distinct required determinations. -/
theorem a_measure_subject_to_incompatible_requirements_in_successive_conditions_cannot_remain_fitting_by_retaining_identical_content
    {R : Type}
    (early late : R)
    (firstFit laterFit : R → Prop)
    (first : ∀ r, firstFit r → r = early)
    (second : ∀ r, laterFit r → r = late)
    (unequal : early ≠ late) :
    ¬ (∃ r, firstFit r ∧ laterFit r) := fun ⟨r,h,k⟩ => unequal ((first r h).symm.trans (second r k))

/-- I-II.97.1, arg. 3. The objection reasons from an initially right law to the preservation of its legislative standing through an unchanging notion of rightness. -/
theorem regarding_legal_rectitude_as_absolute_would_perpetuate_a_law_which_was_once_right
    {T : Type}
    (first subsequent : T)
    (right law : T → Prop)
    (initial : law first)
    (justice : ∀ t, law t → right t)
    (absolute : right first → right subsequent)
    (sufficiency : right subsequent → law subsequent) :
    law subsequent := sufficiency (absolute (justice first initial))

/-- I-II.97.1, ad 3. Legal rectitude is relative to common usefulness. The earlier rule can cease to fit when the relevant condition disappears. The proof also rules out an unconditional persistence of legal rectitude. -/
theorem a_once_right_rule_can_cease_to_be_right_when_its_proportion_to_public_utility_ceases
    {T : Type}
    (first later : T)
    (right proportionate : T → Prop)
    (once : right first)
    (alteration : ¬ proportionate later)
    (endOfLaw : ∀ t, right t → proportionate t) :
    (right first ∧ ¬ right later) ∧ ¬ (∀ s t, right s → right t) := by
  have h := Aquinas.MoralChangeOfLaw.altered_circumstances_can_remove_a_laws_fitness right proportionate first later once alteration endOfLaw
  exact ⟨h,fun all => h.2 (all first later h.1)⟩

/-- I-II.97.1, s. c.. Augustine’s dialogue distinguishes two conditions of the same people. Aquinas invokes a government fitted to each condition. This is an example of potentially just change, not an unconditional recommendation of one constitution. -/
theorem augustines_contrast_between_a_temperate_electorate_and_sale_of_votes_exhibits_a_just_change_in_a_temporal_law
    {T : Type}
    (earlier later : T)
    (trustworthy sellsVotes entitled : T → Prop)
    (before : trustworthy earlier)
    (after : sellsVotes later)
    (permission : ∀ t, trustworthy t → entitled t)
    (disqualification : ∀ t, sellsVotes t → ¬ entitled t) :
    (entitled earlier ∧ ¬ entitled later) ∧ earlier ≠ later := by
  have y := permission earlier before
  have n := disqualification later after
  exact ⟨⟨y,n⟩,fun e => n (e ▸ y)⟩

/-- I-II.97.2, arg. 1. The analogy of arts and statutes takes the improved rational design as sufficient in both subjects. -/
theorem a_technical_improvement_justifies_legislative_revision_only_if_the_ground_for_changing_an_art_carries_over_to_law
    {C : Type}
    (revision : C)
    (betterDesign changeInArt changeInLaw : C → Prop)
    (advance : betterDesign revision)
    (art : ∀ c, betterDesign c → changeInArt c)
    (analogy : ∀ c, changeInArt c → changeInLaw c) :
    changeInLaw revision := analogy revision (art revision advance)

/-- I-II.97.2, ad 1. The proof takes the earlier quantitative example of benefit falling short of loss and applies it to revision. Aquinas’s appeal to established practice supplies the additional cost. The natural numbers only illustrate the comparison. -/
theorem a_reform_with_positive_gain_can_still_fail_a_common_good_test_that_counts_the_cost_of_breaking_custom
    (admissible : Nat → Nat → Prop)
    (criterion : ∀ gain loss, admissible gain loss → loss ≤ gain) :
    ∃ gain loss : Nat, 0 < gain ∧ ¬ admissible gain loss := by
  obtain ⟨gain,loss,positive,deficit⟩ := Aquinas.MoralChangeOfLaw.some_gain_can_fail_to_offset_loss
  exact ⟨gain,loss,positive,fun h => deficit (criterion gain loss h)⟩

/-- I-II.97.2, arg. 2. The objection appeals to past reforms which removed grave inconveniences. Its historical premise yields a successful case. Moving to every possible gain requires an additional generalization. -/
theorem successful_removal_of_an_old_defect_establishes_some_reason_to_revise_without_deciding_every_proposed_improvement
    {R : Type}
    (reform : R)
    (improves removesDefect warranted : R → Prop)
    (past : improves reform ∧ removesDefect reform)
    (reason : ∀ r, removesDefect r → warranted r) :
    ∃ r, improves r ∧ warranted r := ⟨reform,past.1,reason reform past.2⟩

/-- I-II.97.2, ad 2. The reply grants the past cases and gives necessity or great utility as a reason for change. A smaller gain which fails to compensate for disturbance separates this admission from unrestricted reform. -/
theorem the_existence_of_a_necessary_reform_is_compatible_with_leaving_a_smaller_improvement_unenacted
    {R : Type}
    (major minor : R)
    (improves necessary offsetsCost enact : R → Prop)
    (remedy : improves major ∧ necessary major)
    (smaller : improves minor ∧ ¬ offsetsCost minor)
    (necessity : ∀ r, necessary r → enact r)
    (assessment : ∀ r, enact r → offsetsCost r) :
    (∃ r, improves r ∧ enact r) ∧ ¬ (∀ r, improves r → enact r) := ⟨⟨major,remedy.1,necessity major remedy.2⟩,fun all => smaller.2 (assessment minor (all minor smaller.1))⟩

/-- I-II.97.2, arg. 3. The objection relies on the time required for knowledge of particulars. A newly discovered detail establishes the possibility of improving the legal judgment without measuring the social cost of revision. -/
theorem later_experience_can_reveal_a_relevant_detail_which_an_earlier_framer_did_not_yet_know
    {T F : Type}
    (early late : T)
    (fact : F)
    (knows : T → F → Prop)
    (bearsOnRule : F → Prop)
    (learning : ¬ knows early fact ∧ knows late fact)
    (relevance : bearsOnRule fact) :
    (∃ f, bearsOnRule f ∧ ¬ knows early f ∧ knows late f) ∧ early ≠ late := ⟨⟨fact,relevance,learning⟩,fun e => learning.1 (e.symm ▸ learning.2)⟩

/-- I-II.97.2, s. c.. The canonical text about ancestral traditions gives a case against discarding received practice. Its rebuke is applied here to the historical object of the norm. -/
theorem the_canonical_rebuke_of_a_break_with_received_traditions_has_an_inherited_practice_as_its_object
    {R : Type}
    (tradition : R)
    (inherited broken subjectToRebuke : R → Prop)
    (legacy : inherited tradition)
    (canon : ∀ r, inherited r → broken r → subjectToRebuke r) :
    (broken tradition → subjectToRebuke tradition) ∧ (¬ subjectToRebuke tradition → ¬ broken tradition) := by
  have h := canon tradition legacy
  exact ⟨h,fun n b => n (h b)⟩

/-- I-II.97.3, arg. 1. The objector transfers the immutability of the source to human enactments derived from it. -/
theorem a_customs_inability_to_change_the_divine_source_excludes_change_to_civil_law_only_if_the_two_scopes_must_coincide
    {C : Type}
    (practice : C)
    (changesDivine changesCivil : C → Prop)
    (limit : ¬ changesDivine practice)
    (transfer : ∀ c, changesCivil c → changesDivine c) :
    ¬ changesCivil practice := fun h => limit (transfer practice h)

/-- I-II.97.3, ad 1. Isidore’s rule places reason and authority over bad custom. Repetition can establish a human practice without giving human agents divine legislative power. -/
theorem even_well_established_human_usage_lacks_authority_to_supersede_a_divine_precept
    {C : Type}
    (practice : C)
    (repeated human hasDivineAuthority supersedes : C → Prop)
    (usage : repeated practice ∧ human practice)
    (limits : ∀ c, human c → ¬ hasDivineAuthority c)
    (requirement : ∀ c, supersedes c → hasDivineAuthority c) :
    (repeated practice ∧ ¬ supersedes practice) ∧ ¬ (∀ c, repeated c → supersedes c) := by
  have n := fun h => limits practice usage.2 (requirement practice h)
  exact ⟨⟨usage.1,n⟩,fun all => n (all practice usage.1)⟩

/-- I-II.97.3, arg. 2. The objection treats every departure as a bad act and assumes that a practice entirely composed of bad acts cannot gain the goodness requisite for law. -/
theorem repetition_of_breaches_could_never_generate_a_good_custom_if_every_act_outside_the_wording_were_wrong
    {C A : Type}
    (practice : C)
    (inPractice : A → C → Prop)
    (outside wrong : A → Prop)
    (good law : C → Prop)
    (departures : ∀ a, inPractice a practice → outside a)
    (forbidden : ∀ a, outside a → wrong a)
    (accumulation : (∀ a, inPractice a practice → wrong a) → ¬ good practice)
    (measure : ∀ c, law c → good c) :
    ¬ law practice := fun h => accumulation (fun a member => forbidden a (departures a member)) (measure practice h)

/-- I-II.97.3, ad 2. Aquinas first denies that the initial act must be bad. Repeated altered conditions can disclose that the old rule is no longer useful. Where its reason remains and its observance remains possible, the legal measure still prevails. -/
theorem an_act_beyond_the_words_can_be_innocent_when_the_reason_for_the_general_rule_fails_in_its_case
    {C : Type}
    (exceptional ordinary : C)
    (outside reasonFails useful practicable blameworthy lawPrevails : C → Prop)
    (exceptionKnown : outside exceptional ∧ reasonFails exceptional)
    (qualification : ∀ c, reasonFails c → ¬ blameworthy c)
    (usual : useful ordinary ∧ practicable ordinary)
    (precedence : ∀ c, useful c → practicable c → lawPrevails c) :
    (outside exceptional ∧ ¬ blameworthy exceptional) ∧ lawPrevails ordinary ∧ ¬ (∀ c, outside c → blameworthy c) := by
  have n := qualification exceptional exceptionKnown.2
  exact ⟨⟨exceptionKnown.1,n⟩,precedence ordinary usual.1 usual.2,fun all => n (all exceptional exceptionKnown.1)⟩

/-- I-II.97.3, arg. 3. The private agents contributing to a usage may lack power to legislate. The objector requires the power of repeated practice to be explained by a single contributing agent with legislative authority. -/
theorem an_argument_from_the_individuals_lack_of_public_office_requires_all_customary_authority_to_come_from_an_individual_legislator
    {P : Type}
    (contributes legislates : P → Prop)
    (force : Prop)
    (privatePersons : ∀ p, contributes p → ¬ legislates p)
    (individualSource : force → ∃ p, contributes p ∧ legislates p) :
    ¬ force := fun h => by
  obtain ⟨p,member,authority⟩ := individualSource h
  exact privatePersons p member authority

/-- I-II.97.3, ad 3. For a self-governing community the common will can make law. For a community lacking that power Aquinas treats toleration by the competent superior as evidence of approval. The source of authority differs while customary force can be found in both. -/
theorem public_assent_in_a_free_community_and_toleration_by_the_legislating_superior_supply_different_authorities_for_custom
    {C : Type}
    (free dependent : C)
    (repeated publicAssent tolerated ownPower authorized expresses force : C → Prop)
    (practice : repeated free ∧ repeated dependent)
    (publicWill : publicAssent free ∧ ownPower free)
    (superior : tolerated dependent ∧ ¬ ownPower dependent)
    (freeRule : ∀ c, publicAssent c → ownPower c → authorized c)
    (delegated : ∀ c, tolerated c → authorized c)
    (sign : ∀ c, repeated c → expresses c)
    (legal : ∀ c, authorized c → expresses c → force c) :
    (force free ∧ ownPower free) ∧ (force dependent ∧ ¬ ownPower dependent) ∧ ¬ (∀ c, force c → ownPower c) := by
  have f := Aquinas.MoralChangeOfLaw.custom_can_show_the_communitys_deliberate_judgment repeated authorized expresses force free practice.1 (freeRule free publicWill.1 publicWill.2) sign legal
  have d := Aquinas.MoralChangeOfLaw.custom_can_show_the_communitys_deliberate_judgment repeated authorized expresses force dependent practice.2 (delegated dependent superior.1) sign legal
  exact ⟨⟨f,publicWill.2⟩,⟨d,superior.2⟩,fun all => superior.2 (all dependent d)⟩

/-- I-II.97.3, s. c.. Augustine’s letter on Saturday fasting restricts this appeal to customary observance to matters Scripture leaves open. The additional disciplinary sentence in the medieval canon is distinguished from the letter’s next sentence about guarding charity. -/
theorem augustines_fasting_example_qualifies_customary_discipline_by_the_absence_of_a_determinate_scriptural_settlement
    {U : Type}
    (fast : U)
    (openInScripture inherited bindingUsage overrulesScripture : U → Prop)
    (scripture : openInScripture fast)
    (custom : inherited fast)
    (rule : ∀ u, openInScripture u → inherited u → bindingUsage u)
    (scope : ∀ u, openInScripture u → ¬ overrulesScripture u) :
    (bindingUsage fast ∧ ¬ overrulesScripture fast) ∧ ¬ (∀ u, bindingUsage u → overrulesScripture u) := by
  have y := rule fast scripture custom
  have n := scope fast scripture
  exact ⟨⟨y,n⟩,fun all => n (all fast y)⟩

/-- I-II.97.4, arg. 1. The objection presumes a particular dispensation sacrifices the common good. It appeals to the relative worth of the political good for its moral rejection. -/
theorem preferring_private_convenience_at_the_expense_of_public_good_would_exclude_a_dispensation_if_every_permission_were_such_a_preference
    {C : Type}
    (permit : C)
    (dispensation sacrificesCommon justified : C → Prop)
    (petition : dispensation permit)
    (inference : ∀ c, dispensation c → sacrificesCommon c)
    (order : ∀ c, sacrificesCommon c → ¬ justified c) :
    ¬ justified permit := order permit (inference permit petition)

/-- I-II.97.4, ad 1. Aquinas applies the common good through the exception. Entrustment, a real exception and public benefit together justify the case under the earlier account of stewardship. -/
theorem the_public_benefit_of_a_particular_exception_can_explain_how_a_governor_may_favor_a_petitioner_consistently_with_the_laws_end
    {C : Type}
    (petition : C)
    (entrusted publicGood unusual dispensable privateOnly : C → Prop)
    (office : entrusted petition)
    (purpose : publicGood petition)
    (case : unusual petition)
    (rule : ∀ c, entrusted c → publicGood c → unusual c → dispensable c)
    (opposition : ∀ c, publicGood c → ¬ privateOnly c) :
    (dispensable petition ∧ ¬ privateOnly petition) ∧ ¬ (∀ c, dispensable c → privateOnly c) := by
  have h := Aquinas.MoralChangeOfLaw.dispensation_requires_stewardship_and_a_fit_case entrusted publicGood unusual dispensable petition office purpose case rule
  have n := opposition petition purpose
  exact ⟨⟨h,n⟩,fun all => n (all petition h)⟩

/-- I-II.97.4, arg. 2. Deuteronomy 1 speaks of hearing the small and great. The objection reads every difference of treatment as a preference of persons. -/
theorem equal_hearing_in_deuteronomy_excludes_case_specific_treatment_only_under_the_objectors_identification_of_difference_with_partiality
    {C : Type}
    (petition : C)
    (special preferential just : C → Prop)
    (difference : special petition)
    (assumption : ∀ c, special c → preferential c)
    (deuteronomy : ∀ c, preferential c → ¬ just c) :
    ¬ just petition := deuteronomy petition (assumption petition difference)

/-- I-II.97.4, ad 2. The reply distinguishes unequal conditions of the persons and acceptance of persons as such. The difference has to be germane to the law’s purpose. -/
theorem different_treatment_on_relevant_grounds_refutes_an_unqualified_identification_of_unequal_treatment_with_partiality
    {C : Type}
    (caseAtHand : C)
    (different relevant arbitrary preferential : C → Prop)
    (circumstances : different caseAtHand ∧ relevant caseAtHand)
    (grounds : ∀ c, relevant c → ¬ arbitrary c)
    (favoritism : ∀ c, preferential c → arbitrary c) :
    (different caseAtHand ∧ ¬ preferential caseAtHand) ∧ ¬ (∀ c, different c → preferential c) := by
  have n := fun h => grounds caseAtHand circumstances.2 (favoritism caseAtHand h)
  exact ⟨⟨circumstances.1,n⟩,fun all => n (all caseAtHand circumstances.1)⟩

/-- I-II.97.4, arg. 3. The objection imports the higher authority’s reservation wholesale into a human rule which accords with it. -/
theorem a_human_rules_consonance_with_divine_law_would_transfer_the_limit_on_dispensation_if_every_exception_were_an_exception_to_the_higher_law
    {C : Type}
    (caseAtHand : C)
    (modifiesDivine modifiesCivil : C → Prop)
    (divineLimit : ¬ modifiesDivine caseAtHand)
    (transfer : ∀ c, modifiesCivil c → modifiesDivine c) :
    ¬ modifiesCivil caseAtHand := fun h => divineLimit (transfer caseAtHand h)

/-- I-II.97.4, ad 3. Aquinas distinguishes common natural principles, conclusions whose usual application can fail, and the competence to dispense a divine precept. Even a justified exception to a secondary conclusion gives its governor no authority to dispense divine law without a special commission. -/
theorem universally_fitting_principles_secondary_conclusions_with_exceptions_and_reserved_divine_authority_have_different_limits
    {C : Type}
    (primary secondary official : C)
    (fitsEverywhere failsInCase licensedException delegatedByGod dispensesDivine : C → Prop)
    (universal : fitsEverywhere primary)
    (exceptionless : ∀ c, fitsEverywhere c → ¬ failsInCase c)
    (unusual : failsInCase secondary)
    (customaryRule : ∀ c, failsInCase c → licensedException c)
    (restriction : ∀ c, dispensesDivine c → delegatedByGod c)
    (notEntrusted : ¬ delegatedByGod official) :
    (¬ failsInCase primary ∧ licensedException secondary) ∧ ¬ dispensesDivine official ∧ primary ≠ secondary := by
  have n := exceptionless primary universal
  exact ⟨⟨n,customaryRule secondary unusual⟩,fun h => notEntrusted (restriction official h),fun e => n (e.symm ▸ unusual)⟩

/-- I-II.97.4, s. c.. In 1 Corinthians 9:16–18 Paul names his charge to preach the gospel. Aquinas takes the verse as evidence for the language of entrusted stewardship. The further competence to dispense a particular civil law needs its own argument. -/
theorem pauls_entrusted_gospel_stewardship_exemplifies_an_office_received_and_does_not_require_self_appointment
    {P O : Type}
    (paul : P)
    (gospel : O)
    (entrusted owesAccount : P → O → Prop)
    (appointedSelf : P → O → Prop)
    (apostle : entrusted paul gospel)
    (office : ∀ p x, entrusted p x → owesAccount p x)
    (commission : ¬ appointedSelf paul gospel) :
    (owesAccount paul gospel ∧ ¬ appointedSelf paul gospel) ∧ ¬ (∀ p x, owesAccount p x → appointedSelf p x) := by
  have a := office paul gospel apostle
  exact ⟨⟨a,commission⟩,fun all => commission (all paul gospel a)⟩

end Aquinas.ChangingConditionsCustomAndEntrustedDispensation
