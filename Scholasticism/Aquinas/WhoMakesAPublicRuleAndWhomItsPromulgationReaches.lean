import Scholasticism.Aquinas.DesireAttentionAndIgnorance
import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.TheCustodianOfTheCommunityAndPublicPromulgation

namespace Aquinas.WhoMakesAPublicRuleAndWhomItsPromulgationReaches

/-- I-II.90.1, arg. 3. Ulpian in Digest 1.4.1 derives imperial constitutional power from its conferral by the people. He distinguishes an individual benefit conferred for merit from dispositions that can follow into comparable cases. Legal force in the first case does not settle extension to a second. -/
theorem an_imperial_benefit_for_one_person_can_have_juridical_force_without_furnishing_a_precedent_for_another
    {P D : Type}
    (recipient another : P)
    (grant : D)
    (disposition : D → Prop)
    (applies : D → P → Prop)
    (general : D → Prop)
    (personal : disposition grant ∧ applies grant recipient)
    (separate : another ≠ recipient)
    (scope : ∀ p, applies grant p → p = recipient)
    (equalApplication : ∀ d, general d → ∀ p, applies d p) :
    (disposition grant ∧ applies grant recipient ∧ ¬ applies grant another) ∧ ¬ general grant ∧ ¬ (∀ d, disposition d → general d) := by
  have n := fun h => separate (scope _ h)
  have ng := fun g => n (equalApplication _ g another)
  exact ⟨⟨personal.1,personal.2,n⟩,ng,fun all => ng (all _ personal.1)⟩

/-- I-II.90.1, ad 2. Cajetan distinguishes the singular conclusion of cognition, which can be formed in the intellect, from choice or execution as a conclusion in exercise. The normative principle can be retained across both active and sleeping conditions. -/
theorem retaining_a_practical_principle_and_its_possible_application_does_not_require_presently_executing_the_conclusion
    {T : Type}
    (awake asleep : T)
    (holds considers chooses : T → Prop)
    (rule : holds awake ∧ holds asleep)
    (actual : chooses awake)
    (absent : ¬ considers asleep)
    (applied : ∀ t, chooses t → considers t) :
    (holds awake ∧ chooses awake ∧ considers awake) ∧ (holds asleep ∧ ¬ chooses asleep) ∧ awake ≠ asleep ∧ ¬ (∀ t, holds t → chooses t) := by
  have no := fun c => absent (applied _ c)
  exact ⟨⟨rule.1,actual,applied _ actual⟩,⟨rule.2,no⟩,fun eq => no (eq ▸ actual),fun all => no (all _ rule.2)⟩

/-- I-II.90.2, arg. 3. Isidore Etymologies II.10.3 and V.3 expressly qualify the maxim about a rationally grounded rule by its fitting religion and discipline and furthering welfare. The objector cites the conditional before that qualification. A private rational arrangement can meet two conditions and fail the third. -/
theorem isidores_qualifications_on_religion_discipline_and_welfare_restrict_the_inference_from_a_private_rational_arrangement
    {N : Type}
    (arrangement : N)
    (coherent fitsReligion suitsDiscipline aidsWelfare eligible : N → Prop)
    (privateReason : coherent arrangement)
    (conditions : fitsReligion arrangement ∧ suitsDiscipline arrangement ∧ ¬ aidsWelfare arrangement)
    (warrant : ∀ n, eligible n → fitsReligion n ∧ suitsDiscipline n ∧ aidsWelfare n) :
    (coherent arrangement ∧ fitsReligion arrangement ∧ suitsDiscipline arrangement) ∧ ¬ eligible arrangement ∧ ¬ (∀ n, coherent n → eligible n) := by
  have n := fun e => conditions.2.2 (warrant _ e).2.2
  exact ⟨⟨privateReason,conditions.1,conditions.2.1⟩,n,fun all => n (all _ privateReason)⟩

/-- I-II.90.2, s. c.. The Leonine apparatus distinguishes the wording for citizens, a reading for all, and an omitted qualifier. Isidore excludes drafting solely for a private interest. A common end does not require that the present act give each member the same immediate benefit. -/
theorem a_civic_end_shared_by_the_community_can_be_served_by_a_precept_immediately_benefiting_one_member
    {P A K E : Type}
    (beneficiary other : P)
    (award repair : A)
    (common : E)
    (kind : A → K)
    (endOf : A → E)
    (helps : A → P → Prop)
    (kinds : kind award ≠ kind repair)
    (aim : endOf award = common ∧ endOf repair = common)
    (immediate : helps award beneficiary ∧ ¬ helps award other) :
    (endOf award = endOf repair ∧ kind award ≠ kind repair) ∧ (helps award beneficiary ∧ ¬ helps award other) ∧ ¬ (∀ a p, endOf a = common → helps a p) := by
  have h := Aquinas.AStandardInReasonAndTheCommonEndOfAction.two_actions_of_different_kinds_can_share_one_end_without_sharing_a_species award repair common kind endOf kinds aim
  exact ⟨h.1,immediate,fun all => immediate.2 (all _ other aim.1)⟩

/-- I-II.90.2, co.. Ethics V.1 follows the description of legal justice with a distinction between well-framed and hastily framed laws. A common end supplies a criterion for judging the means. Direction to the shared good by itself does not show equal success for each ordinance. -/
theorem two_enactments_can_aim_at_the_civic_good_while_differing_in_how_well_they_preserve_its_conditions
    {D : Type}
    (sound hasty : D)
    (aims fitsMeans preserves : D → Prop)
    (endBoth : aims sound ∧ aims hasty)
    (fitting : fitsMeans sound ∧ ¬ fitsMeans hasty)
    (caseRule : ∀ d, aims d → (preserves d ↔ fitsMeans d)) :
    (aims sound ∧ preserves sound) ∧ (aims hasty ∧ ¬ preserves hasty) ∧ sound ≠ hasty ∧ ¬ (∀ d, aims d → preserves d) := by
  have y := (caseRule _ endBoth.1).2 fitting.1
  have n := fun h => fitting.2 ((caseRule _ endBoth.2).1 h)
  exact ⟨⟨endBoth.1,y⟩,⟨endBoth.2,n⟩,fun eq => n (eq ▸ y),fun all => n (all _ endBoth.2)⟩

/-- I-II.90.3, s. c.. Isidore distinguishes the people from the plebs. Gaius Institutes I.3 explains that under the Hortensian law a plebiscite can bind the whole people including patricians. The constituency that determined a measure and the set of persons within its reach are separate relations. -/
theorem a_plebiscite_may_bind_the_entire_people_without_every_bound_class_having_been_part_of_the_enacting_assembly
    {P : Type}
    (plebeian patrician : P)
    (citizen partOfAssembly subjectToMeasure : P → Prop)
    (members : citizen plebeian ∧ partOfAssembly plebeian)
    (excluded : citizen patrician ∧ ¬ partOfAssembly patrician)
    (effect : ∀ p, citizen p → subjectToMeasure p) :
    (partOfAssembly plebeian ∧ subjectToMeasure plebeian) ∧ (subjectToMeasure patrician ∧ ¬ partOfAssembly patrician) ∧ plebeian ≠ patrician ∧ ¬ (∀ p, subjectToMeasure p → partOfAssembly p) := by
  have h := effect _ excluded.1
  exact ⟨⟨members.2,effect _ members.1⟩,⟨h,excluded.2⟩,fun eq => excluded.2 (eq ▸ members.2),fun all => excluded.2 (all _ h)⟩

/-- I-II.90.3, ad 1. Lombard reads Romans 2:14–16 as defeating an excuse based on the absence of written law and distinguishes renewed fulfillment. Aquinas cites the work written in the hearts to explain participation in another’s rule. The case does not confer legislative office. -/
theorem moral_testimony_in_the_heart_can_make_a_person_answerable_without_an_office_to_legislate_or_possession_of_the_written_law
    {O A : Type}
    (wrong right : O)
    (good evil : A)
    (chosen : O → A)
    (judgesGood judgesEvil : O → A → Prop)
    (aided written liable saved faith canLegislate : O → Prop)
    (discerns : ∀ c, judgesGood c good ∧ judgesEvil c evil)
    (opposed : ∀ c a, judgesEvil c a → ¬ judgesGood c a)
    (wrongChoice : chosen wrong = evil)
    (rightChoice : chosen right = good)
    (aid : ∀ c, chosen c = good → aided c)
    (noText : ¬ written wrong)
    (answerable : ∀ c, judgesEvil c (chosen c) → liable c)
    (salvation : saved right)
    (renewal : ∀ c, saved c → aided c ∧ faith c)
    (privatePerson : ¬ canLegislate wrong) :
    (judgesEvil wrong (chosen wrong) ∧ liable wrong ∧ ¬ canLegislate wrong) ∧ (chosen right = good ∧ aided right ∧ faith right) ∧ ¬ (∀ c, liable c → written c) ∧ ¬ (∀ c, liable c → canLegislate c) := by
  have h := Lombard.the_absence_of_the_written_law_does_not_excuse_a_recognized_wrong_or_supply_the_grace_and_faith_of_the_salvific_reading wrong right good evil chosen judgesGood judgesEvil aided written liable saved faith discerns opposed wrongChoice rightChoice aid noText answerable salvation renewal
  exact ⟨⟨h.1.1,h.1.2.1,privatePerson⟩,h.2.1,h.2.2.1,fun all => privatePerson (all _ h.1.2.1)⟩

/-- I-II.90.3, ad 2. The main reading monere means admonish; a group of witnesses gives movere. Ethics X.9 expressly allows individual instruction to suit its particular pupil. Actual persuasion of a willing pupil cannot confer the enforcement available to a public lawgiver. -/
theorem an_adviser_can_move_a_willing_pupil_without_public_power_over_an_unpersuaded_hearer
    {P : Type}
    (mentor pupil other : P)
    (advises persuades : P → P → Prop)
    (publicCharge canEnforce : P → Prop)
    (outreach : advises mentor pupil ∧ advises mentor other)
    (reception : persuades mentor pupil ∧ ¬ persuades mentor other)
    (privateTeach : ¬ publicCharge mentor)
    (office : ∀ p, canEnforce p → publicCharge p) :
    (advises mentor pupil ∧ persuades mentor pupil) ∧ (advises mentor other ∧ ¬ persuades mentor other ∧ ¬ canEnforce mentor) ∧ ¬ (∀ p q, persuades p q → canEnforce p) := by
  have no := fun h => privateTeach (office _ h)
  exact ⟨⟨outreach.1,reception.1⟩,⟨outreach.2,reception.2,no⟩,fun all => no (all _ _ reception.1)⟩

/-- I-II.90.4, arg. 3. The imperial constitution of Theodosius and Valentinian limits retroactive application unless an earlier still-pending matter is expressly provided for. A concluded case and a pending case explicitly covered can have the same past date yet different legal reach. -/
theorem the_code_distinguishes_future_business_and_an_express_exception_for_an_earlier_case_that_is_still_pending
    {C : Type}
    (concluded pending future : C)
    (earlier openCase expresslyCovered prospective applies : C → Prop)
    (past : earlier concluded ∧ earlier pending)
    (finished : ¬ openCase concluded)
    (reserved : openCase pending ∧ expresslyCovered pending)
    (later : prospective future)
    (temporal : ∀ c, prospective c → applies c)
    (exceptionRule : ∀ c, earlier c → (applies c ↔ openCase c ∧ expresslyCovered c)) :
    (¬ applies concluded ∧ applies pending ∧ applies future) ∧ concluded ≠ pending ∧ ¬ (∀ c, earlier c → ¬ applies c) := by
  have n := fun a => finished ((exceptionRule _ past.1).1 a).1
  have y := (exceptionRule _ past.2).2 reserved
  exact ⟨⟨n,y,temporal _ later⟩,fun eq => n (eq.symm ▸ y),fun all => all _ past.2 y⟩

/-- I-II.90.4, s. c.. Gratian gives a rule attributed to Telesphorus concerning the clerical fast from Quinquagesima. He says that the custom of those concerned had not approved it, so that contrary practice does not convict the person of transgression on this ground. The preceding canon on the judge speaks of laws already instituted and confirmed. -/
theorem the_clerical_fast_in_gratians_example_can_have_been_prescribed_without_its_nonobservance_establishing_transgression
    {T : Type}
    (fast accepted : T)
    (announced approved instituted confirmed disobeys incurs : T → Prop)
    (published : announced fast)
    (useOther : approved accepted)
    (noUsage : ¬ approved fast)
    (publication : ∀ t, announced t → instituted t)
    (usage : ∀ t, approved t → confirmed t)
    (impliesUse : ∀ t, confirmed t → approved t)
    (conduct : disobeys fast)
    (test : incurs fast → confirmed fast) :
    (instituted fast ∧ disobeys fast ∧ ¬ incurs fast) ∧ (confirmed accepted ∧ fast ≠ accepted) ∧ ¬ (∀ t, instituted t → disobeys t → incurs t) := by
  have h := Aquinas.TheCustodianOfTheCommunityAndPublicPromulgation.gratians_institution_by_promulgation_and_confirmation_by_usage_mark_two_distinct_juridical_questions fast accepted announced approved instituted confirmed published useOther noUsage publication usage impliesUse
  have no := fun yes => h.1.2 (test yes)
  exact ⟨⟨h.1.1,conduct,no⟩,h.2,fun all => no (all _ h.1.1 conduct)⟩

/-- I-II.90.4, ad 2. Aquinas in Quodlibet I distinguishes neglect from the impediment of imprisonment or a distant place to which the constitution never came. Cajetan supplies the example of failure to communicate it to the cathedral churches. A mere logical possibility of hearing is insufficient for imputable ignorance. -/
theorem ignorance_after_publication_can_have_different_consequences_for_one_who_neglects_notice_and_one_who_cannot_receive_it
    {P : Type}
    (negligent distant : P)
    (due reachable learned attributable excused : P → Prop)
    (office : due negligent)
    (access : reachable negligent)
    (missed : ¬ learned negligent)
    (omissions : ∀ p, due p → reachable p → ¬ learned p → attributable p)
    (fault : ∀ p, attributable p → ¬ excused p)
    (barrier : ¬ reachable distant ∧ ¬ learned distant)
    (protection : ∀ p, ¬ reachable p → ¬ learned p → excused p) :
    (attributable negligent ∧ ¬ excused negligent) ∧ (¬ learned distant ∧ excused distant ∧ ¬ attributable distant) ∧ negligent ≠ distant ∧ ¬ (∀ p, ¬ learned p → attributable p) := by
  have h := Aquinas.DesireAttentionAndIgnorance.ignorance_of_a_binding_norm_can_be_voluntary_through_failure_to_learn negligent due reachable learned attributable excused office access missed omissions fault
  have e := protection _ barrier.1 barrier.2
  have n := fun t => fault _ t e
  exact ⟨h,⟨barrier.2,e,n⟩,fun eq => barrier.1 (eq ▸ access),fun all => n (all _ barrier.2)⟩

/-- I-II.90.4, ad 3. Isidore derives the name of written law from reading while separately describing a long-established custom received as law in the absence of written legislation. Aquinas invokes writing to carry a proclamation forward in time. Persistence in writing gives one mode of enduring access. -/
theorem the_permanence_of_a_written_rule_can_explain_its_reach_without_excluding_the_authority_of_a_reasonable_unwritten_custom
    {N : Type}
    (statute custom : N)
    (written persists learnedByLater usedByCommunity receivedAsLaw : N → Prop)
    (record : written statute ∧ persists statute)
    (knowledge : ∀ n, written n → persists n → learnedByLater n)
    (unwritten : ¬ written custom ∧ usedByCommunity custom)
    (reception : receivedAsLaw custom) :
    learnedByLater statute ∧ (usedByCommunity custom ∧ receivedAsLaw custom ∧ ¬ written custom) ∧ statute ≠ custom ∧ ¬ (∀ n, receivedAsLaw n → written n) := by
  exact ⟨knowledge _ record.1 record.2,⟨unwritten.2,reception,unwritten.1⟩,fun eq => unwritten.1 (eq ▸ record.1),fun all => unwritten.1 (all _ reception)⟩

end Aquinas.WhoMakesAPublicRuleAndWhomItsPromulgationReaches
