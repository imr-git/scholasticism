import Scholasticism.Lombard.AncestralDisorderArguments
namespace Lombard

/-- II.32.1 §§1–6. SCTA pl-l2d32c1-d1e108, pl-l2d32c1-d1e111, pl-l2d32c1-d1e116, pl-l2d32c1-d1e120, pl-l2d32c1-d1e123, pl-l2d32c1-d1e126, pl-l2d32c1-d1e134, pl-l2d32c1-d1e144, pl-l2d32c1-d1e149. Distinguish lessened strength, continued presence, and liability remitted. -/
theorem release_of_liability_and_a_weakened_inclination_do_not_require_extinction {State : Type}
    (before after : State)
    (strength : State → Nat)
    (liable : State → Prop)
    (mitigation : strength after < strength before)
    (remains : 0 < strength after)
    (release : ¬ liable after) :
    strength after ≠ 0 ∧ ¬ liable after ∧ after ≠ before := by
  refine ⟨by omega, release, ?_⟩
  intro identity
  subst after
  exact Nat.lt_irrefl _ mitigation

/-- II.32.4 §§1–3 and 5 §§1–2. SCTA pl-l2d32c4-d1e108, pl-l2d32c4-d1e111, pl-l2d32c4-d1e114, pl-l2d32c5-d1e108, pl-l2d32c5-d1e111. An actual sinful consent cannot be the necessary explanation for a fault already present without that act. -/
theorem the_childs_own_act_cannot_explain_a_fault_held_to_precede_every_personal_act {Person : Type}
    (child : Person)
    (ownConsent actual inherited : Person → Prop)
    (prior : inherited child)
    (noAct : ¬ actual child)
    (motion : ∀ p, ownConsent p → actual p) :
    ¬ ownConsent child ∧ ¬ (∀ p, inherited p → ownConsent p) := by
  have absent : ¬ ownConsent child := fun h => noAct (motion child h)
  exact ⟨absent, fun all => absent (all child prior)⟩

/-- II.32.7 §§1–2. SCTA pl-l2d32c7-d1e108, pl-l2d32c7-d1e111, pl-l2d32c7-d1e114. The presence of a privation presupposes, rather than annihilates, its good subject. -/
theorem a_defect_in_the_soul_presupposes_an_existing_good_subject {Being : Type}
    (soul : Being)
    (good defective : Being → Prop)
    (defect : defective soul)
    (privation : ∀ x, defective x → good x) :
    good soul ∧ ¬ (∀ x, defective x → ¬ good x) := by
  have subjectGood := privation soul defect
  exact ⟨subjectGood, fun total => total soul defect subjectGood⟩

/-- II.32.8. SCTA pl-l2d32c8-d1e108, pl-l2d32c8-d1e111. A claim about equal outcome under equal circumstances leaves distinct natural gifts open. -/
theorem equality_of_outcome_in_the_infant_cases_does_not_imply_equal_natural_gifts {Child Gift Outcome : Type}
    (one two : Child)
    (talent : Child → Gift)
    (outcome : Child → Outcome)
    (natural : talent one ≠ talent two)
    (same : outcome one = outcome two) :
    ¬ (∀ x y, outcome x = outcome y → talent x = talent y) := by
  exact fun uniform => natural (uniform one two same)

/-- II.33.1–2. SCTA pl-l2d33c1-d1e108, pl-l2d33c1-d1e111, pl-l2d33c1-d1e114, pl-l2d33c2-d1e108. Distinct descriptions of a single transgression supply no necessary multiplicity of agents. -/
theorem several_characterizations_of_one_transgression_do_not_require_several_transgressors {Deed Person Fault : Type}
    (act : Deed)
    (adam : Person)
    (pride theft : Fault)
    (agent : Deed → Person)
    (described : Deed → Fault → Prop)
    (origin : agent act = adam)
    (first : described act pride)
    (second : described act theft)
    (distinct : pride ≠ theft) :
    ∃ d, agent d = adam ∧ (∃ x y, x ≠ y ∧ described d x ∧ described d y) := by
  exact ⟨act, origin, pride, theft, distinct, first, second⟩

/-- II.33.3 §§2–5 and 4. SCTA pl-l2d33c3-d1e111, pl-l2d33c3-d1e118, pl-l2d33c3-d1e121, pl-l2d33c3-d1e124. Different comparisons reverse when range of historical injury is distinguished from guilt deserving punishment. -/
theorem a_wider_historical_effect_does_not_prove_the_greater_gravity_of_every_aspect {Sin : Type}
    (adamic other : Sin)
    (reach severity : Sin → Nat)
    (wider : reach other < reach adamic)
    (graver : severity adamic < severity other) :
    ¬ (∀ x y, reach x < reach y → severity x ≤ severity y) := by
  intro rank
  exact Nat.not_le_of_lt graver (rank other adamic wider)

/-- II.33.5 §§1–4. SCTA pl-l2d33c5-d1e108, pl-l2d33c5-d1e113, pl-l2d33c5-d1e116, pl-l2d33c5-d1e120, pl-l2d33c5-d1e123, pl-l2d33c5-d1e128, pl-l2d33c5-d1e131. The restrictive clause in Exodus locates this visitation in the descendant’s own condition. -/
theorem the_exodus_qualification_reconciles_parental_visitation_with_personal_responsibility {Person : Type}
    (child : Person)
    (descends hates visited personallyLiable : Person → Prop)
    (birth : descends child)
    (refuses : ¬ hates child)
    (qualification : ∀ p, visited p → hates p)
    (personal : ∀ p, hates p → personallyLiable p) :
    (∀ p, visited p → personallyLiable p) ∧ ¬ (∀ p, descends p → visited p) := by
  exact ⟨fun p h => personal p (qualification p h), fun all => refuses (qualification child (all child birth))⟩

/-- II.32, SCTA pl-l2d32c2-d1e121. The reported reply contests the supposition that the inherited condition and the manner of conception have additive severity. -/
theorem two_sources_of_a_transmitted_defect_do_not_by_their_number_determine_its_severity
    (parent contribution child : Nat)
    (noGreater : contribution ≤ parent)
    (overlap : child = max parent contribution) :
    child = parent := by
  omega

/-- II.33, SCTA pl-l2d33c2-d1e126. Augustine’s assigned minimum excludes the proposed accumulation when such a charge would increase the penalty. -/
theorem the_lightest_penalty_excludes_an_additional_charge_that_would_exceed_it
    (infant forOriginal : Nat)
    (chargedWithParentalDeeds : Prop)
    (minimum : infant ≤ forOriginal)
    (additional : chargedWithParentalDeeds → forOriginal < infant) :
    ¬ chargedWithParentalDeeds := by
  intro charged
  have heavier := additional charged
  omega

/-- II.33 c.2 §6, SCTA pl-l2d33c2-d1e129. Numbers uses a singular for several serpents, while Exodus uses a plural for one calf. -/
theorem grammatical_number_alone_does_not_determine_the_number_of_things_signified {Utterance Referent : Type}
    (serpent gods : Utterance)
    (first second calf : Referent)
    (plural : Utterance → Prop)
    (refers : Utterance → Referent → Prop)
    (singular : ¬ plural serpent)
    (snakeOne : refers serpent first)
    (snakeTwo : refers serpent second)
    (several : first ≠ second)
    (pluralForm : plural gods)
    (calfAlone : ∀ x, refers gods x ↔ x = calf) :
    ¬ (∀ u x y, ¬ plural u → refers u x → refers u y → x = y) ∧ ¬ (∀ u, plural u → ∃ x y, refers u x ∧ refers u y ∧ x ≠ y) := by
  constructor
  · exact fun rule => several (rule serpent first second singular snakeOne snakeTwo)
  · intro rule
    obtain ⟨x, y, hx, hy, ne⟩ := rule gods pluralForm
    exact ne (((calfAlone x).1 hx).trans ((calfAlone y).1 hy).symm)

/-- II.33 c.5 §5. Jerome’s reported parabolic exposition reads the generations as stages of one agent’s fault. SCTA pl-l2d33c5-d1e134. -/
theorem the_fourth_generation_in_the_moral_reading_need_not_designate_a_fourth_person {Agent Stage : Type}
    (person : Agent)
    (suggestion consent execution boasting : Stage)
    (ofAgent : Stage → Agent)
    (place : Stage → Nat)
    (one : ofAgent suggestion = person ∧ ofAgent consent = person ∧ ofAgent execution = person ∧ ofAgent boasting = person)
    (initial : place suggestion = 1)
    (last : place boasting = 4) :
    ofAgent suggestion = ofAgent boasting ∧ suggestion ≠ boasting ∧ (∃ a b, ofAgent a = ofAgent b ∧ place a ≠ place b) := by
  have same := one.1.trans one.2.2.2.symm
  have different : place suggestion ≠ place boasting := by omega
  exact ⟨same, fun eq => different (congrArg place eq), ⟨suggestion, boasting, same, different⟩⟩

/-- II.32 c.6 §1. The divine institution of human nature is distinguished from a fault subsequently contracted. SCTA pl-l2d32c6-d1e111. -/
theorem continuing_to_create_a_human_nature_does_not_make_its_acquired_fault_part_of_the_original_institution {Feature : Type}
    (soulBodyUnion fault : Feature)
    (instituted continued disordered : Feature → Prop)
    (constitution : instituted soulBodyUnion)
    (preserves : ∀ x, instituted x → continued x)
    (originalGood : ∀ x, instituted x → ¬ disordered x)
    (later : disordered fault) :
    continued soulBodyUnion ∧ ¬ instituted fault ∧ soulBodyUnion ≠ fault := by
  have absent : ¬ instituted fault := fun h => originalGood fault h later
  exact ⟨preserves soulBodyUnion constitution, absent, fun same => absent (same ▸ constitution)⟩

/-- II.33. Augustine recalls the plurality of aspects within the first act while considering other parental acts. SCTA pl-l2d33c2-d1e111. -/
theorem a_plurality_of_fault_descriptions_is_compatible_with_the_attribution_of_the_act_to_adam_alone {Deed Person Fault : Type}
    (act : Deed)
    (adam other : Person)
    (pride theft : Fault)
    (agent : Deed → Person)
    (described : Deed → Fault → Prop)
    (origin : agent act = adam)
    (first : described act pride)
    (second : described act theft)
    (different : pride ≠ theft)
    (another : other ≠ adam) :
    ∃ charged : Person → Prop, charged adam ∧ ¬ charged other ∧ (∀ p, charged p → p = adam) ∧ (∃ d, charged (agent d) ∧ (∃ x y, x ≠ y ∧ described d x ∧ described d y)) := by
  obtain ⟨d, source, aspects⟩ := several_characterizations_of_one_transgression_do_not_require_several_transgressors act adam pride theft agent described origin first second different
  exact ⟨fun p => p = adam, rfl, another, fun _ h => h, d, source, aspects⟩

/-- II.33 c.2 §3. Augustine's two reported generational scopes before Lombard's
own adjudication. Degree one is the nearest parent. SCTA pl-l2d33c2-d1e114. -/
theorem the_near_generation_limit_and_unbounded_accumulation_agree_at_four_and_diverge_at_five :
    ∃ (unbounded limited : Nat → Prop),
      (∀ n, unbounded n ↔ 0 < n) ∧ (∀ n, limited n ↔ 0 < n ∧ n ≤ 4) ∧
      (∀ n, 0 < n → n ≤ 4 → unbounded n ∧ limited n) ∧
      (unbounded 5 ∧ ¬ limited 5) := by
  refine ⟨fun n => 0 < n, fun n => 0 < n ∧ n ≤ 4, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ positive nearby => ⟨positive, positive, nearby⟩, ?_⟩
  decide

/-- II.32. The first opinion appeals to the twofold rite, water and Spirit, in support of the parallel purification of flesh and soul. Another restricts that cleansing to the soul. Compare pl-l2d32c2-d1e114. SCTA pl-l2d32c2-d1e111. -/
theorem two_elements_of_baptism_alone_do_not_determine_two_distinct_subjects_of_purification {Element Subject : Type}
    (water spirit : Element)
    (flesh soul : Subject)
    (elements : water ≠ spirit)
    (subjects : flesh ≠ soul) :
    (∃ assigns : Element → Subject, assigns water = flesh ∧ assigns spirit = soul ∧ assigns water ≠ assigns spirit) ∧ (∃ assigns : Element → Subject, assigns water = soul ∧ assigns spirit = soul ∧ ¬ (∃ x, assigns x = flesh)) := by
  classical
  constructor
  · refine ⟨fun x => if x = water then flesh else soul, ?_⟩
    simp [Ne.symm elements, subjects]
  · exact ⟨fun _ => soul, rfl, rfl, fun ⟨_, same⟩ => subjects same.symm⟩

/-- II.32. The objection iterates a strict bodily increase. One reply denies that two sources must add. The other allows increased bodily defect without a parallel increase in the soul. Compare pl-l2d32c2-d1e118. SCTA pl-l2d32c2-d1e121. -/
theorem a_strict_increase_in_each_generation_is_an_extra_premise_and_need_not_increase_the_souls_defect
    (fleshDegree : Nat → Nat)
    (parentDegree : Nat)
    (objection : ∀ n, fleshDegree n < fleshDegree (n + 1))
    (positive : 0 < parentDegree) :
    (∀ n, fleshDegree 0 + n ≤ fleshDegree n) ∧ (max parentDegree parentDegree = parentDegree ∧ 0 < parentDegree) ∧ (∃ soulDegree : Nat → Nat, ∀ n, fleshDegree n < fleshDegree (n + 1) ∧ soulDegree (n + 1) = soulDegree n) := by
  have growth : ∀ n, fleshDegree 0 + n ≤ fleshDegree n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n prior =>
      have step := objection n
      omega
  have overlap := two_sources_of_a_transmitted_defect_do_not_by_their_number_determine_its_severity parentDegree parentDegree (max parentDegree parentDegree) (Nat.le_refl _) rfl
  exact ⟨growth, ⟨overlap, positive⟩, ⟨fun _ => 0, fun n => ⟨objection n, rfl⟩⟩⟩

/-- II.33. Lombard tests a reading of Augustine as asserting an ancestral surcharge against the minimum penalty assigned in the same work. Compare pl-l2d33c2-d1e123 and pl-l2d33c2-d1e126. SCTA pl-l2d33c2-d1e120. -/
theorem lombards_consistency_test_distinguishes_reporting_ancestral_charges_from_affirming_them {Claim : Type}
    (ancestralThesis : Claim)
    (discusses affirms : Claim → Prop)
    (infant forOriginal : Nat)
    (charged : Prop)
    (reported : discusses ancestralThesis)
    (consistency : affirms ancestralThesis → charged)
    (minimum : infant ≤ forOriginal)
    (surcharge : charged → forOriginal < infant) :
    (discusses ancestralThesis ∧ ¬ affirms ancestralThesis) ∧ ¬ (∀ x, discusses x → affirms x) ∧ ¬ charged := by
  have noCharge := the_lightest_penalty_excludes_an_additional_charge_that_would_exceed_it infant forOriginal charged minimum surcharge
  have noAssertion : ¬ affirms ancestralThesis := fun asserts => noCharge (consistency asserts)
  exact ⟨⟨reported, noAssertion⟩, fun rule => noAssertion (rule ancestralThesis reported), noCharge⟩

/-- II.33. After separating inherited fault from personal acts, Lombard restricts the punishment of original fault alone to perpetual loss of vision, expressly excluding material fire and the worm of conscience. SCTA pl-l2d33c2-d1e126. -/
theorem where_original_fault_alone_is_charged_the_loss_of_vision_excludes_material_fire_and_remorse {Person Penalty : Type}
    (child : Person)
    (loss fire remorse : Penalty)
    (ownConsent actual inherited : Person → Prop)
    (imposed : Person → Penalty → Prop)
    (perpetual : Penalty → Prop)
    (inheritedFault : inherited child)
    (noOwnAct : ¬ actual child)
    (action : ∀ p, ownConsent p → actual p)
    (lossImposed : imposed child loss)
    (enduring : perpetual loss)
    (alone : ∀ mode, imposed child mode → mode = loss ∨ actual child)
    (fireSeparate : fire ≠ loss)
    (remorseSeparate : remorse ≠ loss) :
    ¬ ownConsent child ∧ (∀ mode, imposed child mode ↔ mode = loss) ∧ (∃ mode, imposed child mode ∧ perpetual mode) ∧ ¬ imposed child fire ∧ ¬ imposed child remorse := by
  have noConsent := (the_childs_own_act_cannot_explain_a_fault_held_to_precede_every_personal_act child ownConsent actual inherited inheritedFault noOwnAct action).1
  have onlyLoss : ∀ mode, imposed child mode → mode = loss := fun mode h => (alone mode h).resolve_right noOwnAct
  refine ⟨noConsent, ?_, ⟨loss, lossImposed, enduring⟩, fun h => fireSeparate (onlyLoss fire h), fun h => remorseSeparate (onlyLoss remorse h)⟩
  intro mode
  exact ⟨onlyLoss mode, fun same => same.symm ▸ lossImposed⟩

/-- II.33. Augustine locates the rebellion of desire in the penalty following the breach. Its later resistance to the will cannot supply an excuse for the earlier act. SCTA pl-l2d33c3-d1e114. -/
theorem the_resistance_of_desire_arising_as_a_penalty_cannot_excuse_the_original_breach_that_precedes_it {Occasion : Type}
    (breach later : Occasion)
    (resists easy excusedByResistance : Occasion → Prop)
    (before : ¬ resists breach)
    (afterwards : resists later)
    (command : easy breach)
    (excuse : ∀ t, excusedByResistance t → resists t) :
    (easy breach ∧ ¬ excusedByResistance breach) ∧ breach ≠ later ∧ ¬ (∀ t, resists later → excusedByResistance t) := by
  have noExcuse : ¬ excusedByResistance breach := fun h => before (excuse breach h)
  exact ⟨⟨command, noExcuse⟩, fun h => before (h ▸ afterwards), fun rule => noExcuse (rule breach afterwards)⟩

/-- II.33. Augustine compares two temporal consequences that can remain after pardon, exile from paradise and bodily mortality. The belief concerning the parents’ final deliverance is expressly attributed to the blood of Christ. SCTA pl-l2d33c4-d1e108. SCTA pl-l2d33c4-d1e111. -/
theorem release_of_the_first_parents_from_final_punishment_does_not_entail_immediate_return_or_exemption_from_death {Person : Type}
    (parent reconciled : Person)
    (forgiven deliveredFromFinal restoredInLife exemptFromDeath undergoesDeath : Person → Prop)
    (pardon : forgiven parent)
    (redemption : deliveredFromFinal parent)
    (exile : ¬ restoredInLife parent)
    (remission : forgiven reconciled)
    (mortality : undergoesDeath reconciled)
    (exemption : ∀ p, exemptFromDeath p → ¬ undergoesDeath p) :
    (forgiven parent ∧ deliveredFromFinal parent ∧ ¬ restoredInLife parent) ∧ (forgiven reconciled ∧ ¬ exemptFromDeath reconciled) ∧ ¬ (∀ p, forgiven p → restoredInLife p ∧ exemptFromDeath p) := by
  have mortal : ¬ exemptFromDeath reconciled := fun h => exemption reconciled h mortality
  exact ⟨⟨pardon, redemption, exile⟩, ⟨remission, mortal⟩, fun universal => exile (universal parent pardon).1⟩

/-- II.33. The offense occurring at the root of human nature transmits defects widely. The text both rejects its supremacy in every respect and affirms the pardon of its perpetrators. Read with SCTA pl-l2d33c4-d1e108, pl-l2d33c4-d1e111. SCTA pl-l2d33c3-d1e124. -/
theorem adams_transmitted_injury_is_widespread_even_though_the_original_transgressor_can_receive_pardon {Fault Person : Type}
    (original later : Fault)
    (adam : Person)
    (reach severity : Fault → Nat)
    (committed : Person → Fault → Prop)
    (pardoned : Person → Prop)
    (range : reach later < reach original)
    (greaterPenalty : severity original < severity later)
    (authorship : committed adam original)
    (conversion : pardoned adam) :
    (committed adam original ∧ pardoned adam) ∧ ¬ (∀ x y, reach x < reach y → severity x ≤ severity y) ∧ ¬ (∀ p, committed p original → ¬ pardoned p) := by
  have comparison := a_wider_historical_effect_does_not_prove_the_greater_gravity_of_every_aspect original later reach severity range greaterPenalty
  exact ⟨⟨authorship, conversion⟩, comparison, fun exclusion => exclusion adam authorship conversion⟩

/-- II.33. The mention of near generations is explained by the opportunity of seeing and imitating a parent. Guilt for imitating an evil example has no fourth-generation cutoff. SCTA pl-l2d33c5-d1e128. SCTA pl-l2d33c5-d1e131. -/
theorem the_generations_named_as_witnesses_to_parental_example_do_not_fix_the_limit_of_personal_guilt_by_imitation {Person : Type}
    (innocent distant : Person)
    (parentSinned hatesGod visited imitatesEvil culpable : Person → Prop)
    (degree : Person → Nat)
    (descent : parentSinned innocent)
    (upright : ¬ hatesGod innocent)
    (visitation : ∀ p, visited p → hatesGod p)
    (imitation : imitatesEvil distant)
    (distantDegree : 4 < degree distant)
    (responsibility : ∀ p, imitatesEvil p → culpable p) :
    (parentSinned innocent ∧ ¬ visited innocent) ∧ (culpable distant ∧ 4 < degree distant) ∧ ¬ (∀ p, culpable p → degree p ≤ 4) := by
  have spared := visited_parental_fault_requires_the_childs_own_imitation innocent hatesGod visited parentSinned descent upright visitation
  have personal := responsibility distant imitation
  exact ⟨spared, ⟨personal, distantDegree⟩, fun cutoff => Nat.not_le_of_lt distantDegree (cutoff distant personal)⟩

/-- II.33. Ham and Canaan occupy distinct narrative roles. Jerome takes the shift between the mocker and the person named in the sentence as an occasion for the figure of a fault developing within one agent. SCTA pl-l2d33c5-d1e134. SCTA pl-l2d33c5-d1e137. -/
theorem different_persons_in_the_narrative_of_ham_and_canaan_need_not_be_different_agents_in_its_moral_interpretation {Person Stage : Type}
    (ham canaan subject : Person)
    (impulse consent doing boasting : Stage)
    (agentOf : Stage → Person)
    (place : Stage → Nat)
    (mocks namedInSentence : Person → Prop)
    (narrative : mocks ham ∧ namedInSentence canaan)
    (distinctPeople : ham ≠ canaan)
    (one : agentOf impulse = subject ∧ agentOf consent = subject ∧ agentOf doing = subject ∧ agentOf boasting = subject)
    (initial : place impulse = 1)
    (last : place boasting = 4) :
    (mocks ham ∧ namedInSentence canaan ∧ ham ≠ canaan) ∧ (agentOf impulse = agentOf boasting ∧ impulse ≠ boasting) ∧ ¬ (∀ x y, place x ≠ place y → agentOf x ≠ agentOf y) := by
  have reading := the_fourth_generation_in_the_moral_reading_need_not_designate_a_fourth_person subject impulse consent doing boasting agentOf place one initial last
  obtain ⟨x, y, shared, ordered⟩ := reading.2.2
  exact ⟨⟨narrative.1, narrative.2, distinctPeople⟩, ⟨reading.1, reading.2.1⟩, fun h => h x y ordered shared⟩

/-- II.33. The initial impulses described in the reported reading of Ezekiel are distinguished from the deliberately retained delight in II.24. Absence of a plan for a further deed does not distinguish these cases by itself. SCTA pl-l2d33c5-d1e134. -/
theorem the_first_impulse_and_willingly_prolonged_delight_are_distinct_even_where_neither_includes_a_plan_of_action {Act : Type}
    (first retained : Act)
    (initialImpulse lingers plan grave : Act → Prop)
    (beginning : initialImpulse first)
    (incipient : ∀ x, initialImpulse x → ¬ grave x)
    (noPlanFirst : ¬ plan first)
    (dwelling : lingers retained)
    (noPlanRetained : ¬ plan retained)
    (chosenDelight : ∀ x, lingers x → grave x) :
    (¬ plan first ∧ ¬ grave first) ∧ (¬ plan retained ∧ grave retained) ∧ first ≠ retained ∧ ¬ (∀ x, grave x → plan x) := by
  have earlier := prolonged_delight_can_be_grave_without_a_plan_for_external_execution retained lingers plan grave dwelling noPlanRetained chosenDelight
  have fleeting := incipient first beginning
  exact ⟨⟨noPlanFirst, fleeting⟩, ⟨noPlanRetained, earlier.1⟩, fun h => fleeting (h ▸ earlier.1), earlier.2⟩

/-- II.32. Chapter 3 takes up chapter 1’s division of remission into release from liability and moderation of a continuing inclination. The continuing condition is now a penalty without imputation of that inherited fault. SCTA pl-l2d32c3-d1e108. -/
theorem a_mitigated_inclination_can_remain_penal_after_baptism_while_ceasing_to_be_imputed_as_fault {State : Type}
    (before after : State)
    (strength : State → Nat)
    (liable penal faultImputed : State → Prop)
    (mitigation : strength after < strength before)
    (remains : 0 < strength after)
    (release : ¬ liable after)
    (former : liable before)
    (survivingBurden : ∀ t, strength t ≠ 0 → penal t)
    (imputation : ∀ t, faultImputed t ↔ liable t) :
    (penal before ∧ faultImputed before) ∧ (penal after ∧ ¬ faultImputed after) ∧ ¬ (∀ t, penal t → faultImputed t) := by
  have earlier := release_of_liability_and_a_weakened_inclination_do_not_require_extinction before after strength liable mitigation remains release
  have priorPositive : strength before ≠ 0 := by omega
  have residual := survivingBurden after earlier.1
  have released : ¬ faultImputed after := fun h => earlier.2.1 ((imputation after).1 h)
  exact ⟨⟨survivingBurden before priorPositive,(imputation before).2 former⟩,⟨residual,released⟩,fun all => released (all after residual)⟩

/-- II.32. Lombard answers the dilemma through its respects. The answering rule specifies divine authorship as penalty and a human or diabolical source as culpable. This is not a rule transferring one authorship to every aspect. SCTA pl-l2d32c3-d1e111. -/
theorem a_penalty_can_be_attributed_to_god_without_attributing_the_fault_under_which_it_originated_to_god {Aspect Agent : Type}
    (penalty fault : Aspect)
    (god human devil : Agent)
    (source : Aspect → Agent)
    (penal : source penalty = god)
    (culpable : source fault = human ∨ source fault = devil)
    (notHuman : god ≠ human)
    (notDevil : god ≠ devil) :
    source fault ≠ god ∧ penalty ≠ fault ∧ ¬ (∀ a, source a = source penalty) ∧ (source fault = human ∨ source fault = devil) := by
  have different : source fault ≠ god := by
    rcases culpable with man | spirit
    · exact fun identity => notHuman (identity.symm.trans man)
    · exact fun identity => notDevil (identity.symm.trans spirit)
  have aspects : penalty ≠ fault := fun same => different ((congrArg source same).symm.trans penal)
  exact ⟨different,aspects,fun uniform => different ((uniform fault).trans penal),culpable⟩

/-- II.32. A past wrong for which liability remains and a continued inclination from which liability is removed are counterexamples to both attempted implications between activity and imputation. SCTA pl-l2d32c1-d1e144. -/
theorem the_completed_offense_and_the_remaining_inclination_separate_continuance_of_an_act_from_continuance_of_its_liability {Case : Type}
    (deed inclination : Case)
    (active liable : Case → Prop)
    (ended : ¬ active deed)
    (unforgiven : liable deed)
    (continues : active inclination)
    (forgiven : ¬ liable inclination) :
    deed ≠ inclination ∧ (∃ x, liable x ∧ ¬ active x) ∧ (∃ x, active x ∧ ¬ liable x) ∧ ¬ (∀ x, active x → liable x) ∧ ¬ (∀ x, liable x → active x) := by
  exact ⟨fun same => ended (same.symm ▸ continues),⟨deed,unforgiven,ended⟩,⟨inclination,continues,forgiven⟩,fun all => forgiven (all inclination continues),fun all => ended (all deed unforgiven)⟩

/-- II.32. Augustine distinguishes the two instructions in Sirach 21:1. Ceasing to repeat an act leaves a further reason for praying about its past liability. SCTA pl-l2d32c1-d1e144. -/
theorem the_injunction_to_seek_forgiveness_for_past_offenses_adds_something_to_the_injunction_not_to_repeat_them {Person : Type}
    (penitent : Person)
    (ceased previouslyOffended liable forgiven shouldAsk : Person → Prop)
    (abstains : ceased penitent)
    (past : previouslyOffended penitent)
    (pending : ¬ forgiven penitent)
    (untilPardon : ∀ p, previouslyOffended p → ¬ forgiven p → liable p)
    (petition : ∀ p, liable p → shouldAsk p) :
    (ceased penitent ∧ shouldAsk penitent) ∧ ¬ (∀ p, ceased p → forgiven p) ∧ ¬ (∀ p, ceased p → ¬ shouldAsk p) := by
  have liability := untilPardon penitent past pending
  have prayer := petition penitent liability
  exact ⟨⟨abstains,prayer⟩,fun general => pending (general penitent abstains),fun complete => complete penitent abstains prayer⟩

/-- II.32. The question assumes a particular foreseen death before baptism. Under the historical objection this gives an instance of judgment and exposes the force of a proposed general prohibition on joining. It requires no assertion that every child dies in that state. SCTA pl-l2d32c6-d1e108. -/
theorem the_case_of_death_before_baptism_makes_the_objection_to_embodiment_possible_without_supposing_every_child_dies_unbaptized {Child : Type}
    (child : Child)
    (joined foreseenDiesBeforeBaptism diesBeforeBaptism incursFault receivesJudgment : Child → Prop)
    (embodiment : joined child)
    (foreseen : foreseenDiesBeforeBaptism child)
    (truth : ∀ p, foreseenDiesBeforeBaptism p → diesBeforeBaptism p)
    (transmission : ∀ p, joined p → incursFault p)
    (judgmentRule : ∀ p, incursFault p → diesBeforeBaptism p → receivesJudgment p) :
    (incursFault child ∧ diesBeforeBaptism child ∧ receivesJudgment child) ∧ ¬ (∀ p, foreseenDiesBeforeBaptism p → ¬ joined p) := by
  have fault := transmission child embodiment
  have death := truth child foreseen
  exact ⟨⟨fault,death,judgmentRule child fault death⟩,fun prohibition => prohibition child foreseen embodiment⟩

/-- II.32. Lombard appeals to the original goodness of the order, including the body fashioned from matter and the soul made from nothing. Its continuation is fitting. This blocks a proposed duty to end the order merely because the creature has introduced a disorder into it. SCTA pl-l2d32c6-d1e111. -/
theorem a_foreseen_fault_in_the_continued_human_order_gives_no_unqualified_obligation_to_abandon_that_order {Feature : Type}
    (union fault : Feature)
    (instituted continued disordered foreseen mustCease : Feature → Prop)
    (constitution : instituted union)
    (preserves : ∀ x, instituted x → continued x)
    (originalGood : ∀ x, instituted x → ¬ disordered x)
    (acquired : disordered fault)
    (foreknowledge : foreseen fault)
    (fitting : ∀ x, instituted x → continued x → ¬ mustCease x) :
    (continued union ∧ ¬ instituted fault ∧ ¬ mustCease union) ∧ ¬ (∀ x, foreseen x → disordered x → mustCease union) := by
  have order := continuing_to_create_a_human_nature_does_not_make_its_acquired_fault_part_of_the_original_institution union fault instituted continued disordered constitution preserves originalGood acquired
  have noDuty := fitting union constitution order.1
  exact ⟨⟨order.1,order.2.1,noDuty⟩,fun proposed => noDuty (proposed fault foreknowledge acquired)⟩

/-- II.32. Hugh presents the institution argument as the argument of others and asks a second question about exposure, distinct from the direct production of a fault. Passing a test about origin alone does not discharge that objection about placement. SCTA pl-l2d32c6-d1e111. -/
theorem hughs_question_about_placing_the_soul_where_a_defect_will_arise_survives_the_denial_of_creating_the_defect {Action : Type}
    (embody : Action)
    (createsFault joinsUnderForeseenNecessity passesOriginTest passesBothTests : Action → Prop)
    (clean : ¬ createsFault embody)
    (placement : joinsUnderForeseenNecessity embody)
    (originCriterion : ∀ x, passesOriginTest x ↔ ¬ createsFault x)
    (bothCriteria : ∀ x, passesBothTests x ↔ (¬ createsFault x ∧ ¬ joinsUnderForeseenNecessity x)) :
    (passesOriginTest embody ∧ ¬ passesBothTests embody) ∧ ¬ (∀ x, passesOriginTest x → passesBothTests x) := by
  have first := (originCriterion embody).2 clean
  have other : ¬ passesBothTests embody := fun h => ((bothCriteria embody).1 h).2 placement
  exact ⟨⟨first,other⟩,fun enough => other (enough embody first)⟩

end Lombard
