import Scholasticism.Lombard.GraceVirtueAndExerciseArguments
import Scholasticism.Aquinas.DivineFavorTheGiftAndItsSubject
import Scholasticism.Aquinas.MoralGraceDivisions

namespace Aquinas.TheBeneficiaryOfGraceAndTheCooperationOfTheWill

/-- I-II.111.1, arg. 1. The objection makes divine acceptance the origin of the gift; its inference treats every sense of making acceptable as efficient causation of God’s love. -/
theorem the_priority_of_divine_favor_to_its_gift_excludes_only_the_gift_as_an_efficient_cause_of_that_favor
    {E : Type}
    (favor gift : E)
    (causes : E → E → Prop)
    (makesAcceptable : E → Prop)
    (giving : causes favor gift)
    (asymmetry : ∀ a b, causes a b → ¬ causes b a)
    (singleMeaning : ∀ e, makesAcceptable e → causes e favor) :
    ¬ makesAcceptable gift := fun h => asymmetry favor gift giving (singleMeaning gift h)

/-- I-II.111.1, ad 1. Colossians 1:12 speaks of made fitness for a share in the saints’ lot. Aquinas attributes that change to the recipient and the prior giving to God. -/
theorem a_gift_can_formally_make_the_recipient_acceptable_while_the_prior_favor_remains_its_efficient_cause
    {G P : Type}
    (grace : G)
    (disciple : P)
    (given forms : G → P → Prop)
    (fitForInheritance : P → Prop)
    (earnsPriorFavor : G → Prop)
    (giving : given grace disciple)
    (inherent : forms grace disciple)
    (formal : ∀ g p, forms g p → fitForInheritance p)
    (gratuity : ¬ earnsPriorFavor grace) :
    (given grace disciple ∧ fitForInheritance disciple) ∧ ¬ (∀ g p, forms g p → earnsPriorFavor g) := ⟨⟨giving,formal grace disciple inherent⟩,fun all => gratuity (all grace disciple inherent)⟩

/-- I-II.111.1, arg. 2. The natural endowment precedes the ability to merit. Absence of preceding personal merit extends beyond the genus the objector is trying to divide. -/
theorem nature_without_antecedent_merit_refutes_the_use_of_unmerited_alone_as_a_difference_of_grace
    {G : Type}
    (reason : G)
    (precededByMerit grace : G → Prop)
    (priorToMeriting : ¬ precededByMerit reason)
    (natural : ¬ grace reason) :
    ¬ (∀ g, ¬ precededByMerit g → grace g) := fun all => natural (all reason priorToMeriting)

/-- I-II.111.1, ad 2. Aquinas distinguishes a due founded on personal merit from a due relative to the natural order God establishes. Neither constitutes God a debtor to creation. -/
theorem a_natural_endowment_and_a_supernatural_gift_can_both_be_unearned_while_only_one_exceeds_what_belongs_to_the_species
    {G : Type}
    (reason elevatedGift : G)
    (dueToMerit dueToNature : G → Prop)
    (rationalSpecies : dueToNature reason ∧ ¬ dueToMerit reason)
    (generosity : ¬ dueToNature elevatedGift ∧ ¬ dueToMerit elevatedGift) :
    (¬ dueToMerit reason ∧ ¬ dueToMerit elevatedGift) ∧ reason ≠ elevatedGift ∧ ¬ (∀ g, ¬ dueToMerit g → ¬ dueToNature g) := ⟨⟨rationalSpecies.2,generosity.2⟩,(fun e => generosity.1 (e ▸ rationalSpecies.1)),fun all => all reason rationalSpecies.2 rationalSpecies.1⟩

/-- I-II.111.1, arg. 3. Romans 3:24 applies both to one gift. The objection concerns the extension of the unqualified word freely. -/
theorem pauls_freely_justified_recipient_is_a_counterexample_to_making_free_bestowal_and_sanctification_opposite_properties
    {G : Type}
    (gift : G)
    (gratuitous sanctifying : G → Prop)
    (paul : gratuitous gift ∧ sanctifying gift) :
    ¬ (∀ g, gratuitous g → ¬ sanctifying g) := fun all => all gift paul.1 paul.2

/-- I-II.111.1, ad 3. Aquinas distinguishes the genus of all free gifts and the technical member of the division left with the common name. The parts divide by the added property. -/
theorem the_common_name_is_retained_for_a_free_gift_whose_purpose_is_not_the_bearers_sanctification
    {G : Type}
    (gift : G)
    (freelyGiven makesBearerHoly specialClass : G → Prop)
    (free : freelyGiven gift)
    (otherPurpose : ¬ makesBearerHoly gift)
    (usage : ∀ g, specialClass g ↔ freelyGiven g ∧ ¬ makesBearerHoly g) :
    specialClass gift ∧ (∀ g, makesBearerHoly g → ¬ specialClass g) := ⟨(usage gift).2 ⟨free,otherPurpose⟩,fun g h s => (usage g).1 s |>.2 <| h⟩

/-- I-II.111.1, s. c.. Ephesians 1:6 supplies the first aspect and Romans 11:6 the exclusion of preceding works. The same freeness is compatible with two purposes. -/
theorem the_pauline_claim_about_works_applies_to_both_a_gift_that_sanctifies_its_recipient_and_one_that_only_serves_another
    {G : Type}
    (adoption ministry : G)
    (earned makesAcceptable : G → Prop)
    (first : makesAcceptable adoption ∧ ¬ earned adoption)
    (second : ¬ makesAcceptable ministry ∧ ¬ earned ministry) :
    (¬ earned adoption ∧ ¬ earned ministry) ∧ adoption ≠ ministry := ⟨⟨first.2,second.2⟩,fun eq => second.1 (eq ▸ first.1)⟩

/-- I-II.111.1, co.. One person can help another on the way to God. The inference distinguishes purpose of the endowment from any holiness its bearer may in fact possess. -/
theorem the_manifestation_given_to_a_minister_for_anothers_good_has_an_office_distinct_from_uniting_its_own_bearer_to_god
    {G P : Type}
    (gift : G)
    (bearer beneficiary : G → P)
    (assists : P → P → Prop)
    (sanctifiesByOffice : G → Prop)
    (other : beneficiary gift ≠ bearer gift)
    (mediation : assists (bearer gift) (beneficiary gift))
    (direction : ∀ g, sanctifiesByOffice g → beneficiary g = bearer g) :
    assists (bearer gift) (beneficiary gift) ∧ ¬ sanctifiesByOffice gift := ⟨mediation,Aquinas.MoralGraceDivisions.a_gift_for_anothers_benefit_does_not_of_itself_justify_its_recipient bearer beneficiary sanctifiesByOffice gift other direction⟩

/-- I-II.111.2, arg. 1. The first objection invokes the previous article about the category of quality but interprets the verb operate efficiently. -/
theorem a_quality_cannot_operate_on_its_subject_if_operation_is_identified_exclusively_with_efficient_action
    {G : Type}
    (grace : G)
    (accident efficientInSubject operating : G → Prop)
    (quality : accident grace)
    (limit : ∀ g, accident g → ¬ efficientInSubject g)
    (meaning : ∀ g, operating g → efficientInSubject g) :
    ¬ operating grace := fun h => limit grace quality (meaning grace h)

/-- I-II.111.2, ad 1. The white surface supplies a parallel to justice in a bearer. The result applies the previous distinction of efficient and formal causality. -/
theorem the_formal_operation_of_a_quality_does_not_require_that_its_subject_efficiently_act_upon_itself
    {S F : Type}
    (surface : S)
    (whiteness : F)
    (has : S → F → Prop)
    (white selfEfficient : S → Prop)
    (color : has surface whiteness)
    (denominates : ∀ s, has s whiteness → white s)
    (different : ¬ selfEfficient surface) :
    white surface ∧ ¬ (∀ s, has s whiteness → selfEfficient s) := Aquinas.DivineFavorTheGiftAndItsSubject.justice_makes_its_bearer_just_by_formal_attribution_without_a_second_efficient_action_by_the_bearer surface whiteness has white selfEfficient color denominates different

/-- I-II.111.2, arg. 2. Augustine’s sermon distinguishes a person made without prior consent from a person justified willingly. The objection takes consent to exclude an operating grace. -/
theorem creation_without_our_consent_and_justification_with_it_are_compatible_with_both_being_works_of_god
    {P : Type}
    (disciple : P)
    (justified consents operatedWithoutChoice : P → Prop)
    (justice : justified disciple)
    (willing : ∀ p, justified p → consents p)
    (incompatible : ∀ p, consents p → ¬ operatedWithoutChoice p) :
    consents disciple ∧ ¬ operatedWithoutChoice disciple := by
  have c := willing disciple justice
  exact ⟨c,incompatible disciple c⟩

/-- I-II.111.2, ad 2. Aquinas distinguishes the presence of a consenting act from its causal priority. The free act is an effect of divine movement. -/
theorem consent_can_be_an_actual_part_of_justification_and_an_effect_of_grace_without_coming_before_its_cause
    {E : Type}
    (grace consent : E)
    (explains : E → E → Prop)
    (occurs : E → Prop)
    (justice : occurs consent)
    (motion : explains grace consent)
    (orderOfCause : ∀ x y, explains x y → ¬ explains y x) :
    occurs consent ∧ ¬ explains consent grace := ⟨justice,orderOfCause grace consent motion⟩

/-- I-II.111.2, arg. 3. The objection limits cooperation to a lower cause. Romans 9:16 then seems to exclude this predicate of grace. -/
theorem romans_nine_excludes_the_title_of_cooperator_for_the_principal_cause_only_under_a_rule_equating_cooperation_with_subordination
    {A : Type}
    (grace will : A)
    (principal aids : A → A → Prop)
    (priority : principal grace will)
    (ruleOfSpeech : ∀ a b, aids a b → ¬ principal a b) :
    ¬ aids grace will := fun h => ruleOfSpeech grace will h priority

/-- I-II.111.2, ad 3. This use of cooperate concerns help toward an already presupposed end. The first agent can first move the intention and then assist the deed. -/
theorem an_agent_that_gives_the_will_its_end_can_help_the_willing_person_attain_that_end_without_losing_priority
    {P E : Type}
    (disciple : P)
    (good : E)
    (movedToWill wills helpedToAct : P → E → Prop)
    (initiative : movedToWill disciple good)
    (assent : ∀ p e, movedToWill p e → wills p e)
    (help : ∀ p e, wills p e → helpedToAct p e) :
    wills disciple good ∧ helpedToAct disciple good := by
  have w := assent disciple good initiative
  exact ⟨w,help disciple good w⟩

/-- I-II.111.2, arg. 4. The objection requires exclusive subjects of the names. The reply will distinguish their effects. -/
theorem one_subject_named_both_operating_and_cooperating_refutes_the_assumption_that_the_division_separates_two_gifts
    {G : Type}
    (grace : G)
    (operates cooperates : G → Prop)
    (both : operates grace ∧ cooperates grace) :
    ¬ (∀ g, operates g → ¬ cooperates g) := fun all => all grace both.1 both.2

/-- I-II.111.2, ad 4. The Master’s argument in II.26 c.8 provides a witness to this reply’s distinction of effects. Aquinas does not need to decide the separate question about the essence of virtue. -/
theorem one_gift_under_two_names_does_not_make_the_preparation_of_the_will_identical_to_assisting_its_exercise
    {G S : Type}
    (gift : G)
    (early later : S)
    (prepares assists : G → S → Prop)
    (acts : S → Prop)
    (first : prepares gift early)
    (second : assists gift later)
    (pending : ¬ acts early)
    (performance : acts later) :
    (∃ g, prepares g early ∧ assists g later) ∧ early ≠ later := by
  have two := Lombard.one_gift_may_have_distinct_preparatory_and_cooperative_effects gift early later prepares assists acts first second pending performance
  exact ⟨two.2,two.1⟩

/-- I-II.111.2, s. c.. In his appeal to God’s operating and cooperating Augustine distinguishes Peter’s initial love from sufficient strength to fulfill his pledge when tested. God’s work in each stage remains a premise. -/
theorem peters_willingness_before_the_denial_and_his_later_fulfillment_distinguish_the_beginning_from_the_perfection_of_love
    {T : Type}
    (promise witness : T)
    (willingLove fulfills assisted : T → Prop)
    (early : willingLove promise ∧ ¬ fulfills promise)
    (later : fulfills witness ∧ assisted witness) :
    (willingLove promise ∧ assisted witness) ∧ promise ≠ witness ∧ ¬ (∀ t, willingLove t → fulfills t) := ⟨⟨early.1,later.2⟩,(fun eq => early.2 (eq.symm ▸ later.1)),fun all => early.2 (all promise early.1)⟩

/-- I-II.111.2, co.. Aquinas divides both motion and abiding gift by effects. When the will commands an outward act, inward strengthening and outward opportunity can help it attain its intended end. -/
theorem the_one_habitual_gift_heals_and_supports_meritorious_action_while_in_actual_motion_the_will_is_moved_and_then_commands
    {G P : Type}
    (grace : G)
    (disciple : P)
    (heals supports operative cooperative : G → Prop)
    (wills commands helpedToExecute : P → Prop)
    (habit : heals grace ∧ supports grace)
    (first : ∀ g, heals g → operative g)
    (second : ∀ g, supports g → cooperative g)
    (command : wills disciple ∧ commands disciple)
    (aid : ∀ p, wills p → commands p → helpedToExecute p) :
    (operative grace ∧ cooperative grace) ∧ (commands disciple ∧ helpedToExecute disciple) := ⟨Aquinas.MoralGraceDivisions.one_habitual_gift_can_operate_and_cooperate_under_different_effects heals supports operative cooperative grace habit first second,command.2,aid disciple command.1 command.2⟩

end Aquinas.TheBeneficiaryOfGraceAndTheCooperationOfTheWill
