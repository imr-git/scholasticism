import Scholasticism.Aquinas.TruthStewardshipAndOccasionsOfHarmDisputed
import Scholasticism.Aquinas.TertiaTeachingAndSigns
import Scholasticism.Aquinas.TheFastAndTheOrderOfTheEvangelists

namespace Aquinas.TheOrderOfProclamationAndTheGroundOfOffense

/-- III.42.1, arg. 1. The objection reads Isaiah 49:6 as a universal horizon for light and salvation. The extra premise needed for the claim about Jesus’ immediate addressees is that each people must receive that light from his own mouth. -/
theorem isaiahs_universal_horizon_demands_personal_preaching_to_each_people_only_if_mediated_instruction_is_excluded
    {G : Type}
    (nations : G)
    (receivesLight directlyTaught : G → Prop)
    (isaiah : receivesLight nations)
    (immediateOnly : ∀ g, receivesLight g → directlyTaught g) :
    directlyTaught nations := immediateOnly _ isaiah

/-- III.42.1, ad 1. The reply explains the promised reach of Christ’s teaching by the disciples’ commission. Mission, delivery of instruction and agency connect the ultimate hearers to the original teacher even if he did not personally address them. -/
theorem a_figure_promised_as_light_to_the_nations_can_teach_them_by_sending_disciples
    {P G : Type}
    (christ disciple : P)
    (nations : G)
    (sends : P → P → Prop)
    (addresses teachesThrough : P → G → Prop)
    (commission : sends christ disciple)
    (testimony : addresses disciple nations)
    (agency : ∀ p q g, sends p q → addresses q g → teachesThrough p g)
    (limit : ¬ addresses christ nations) :
    (teachesThrough christ nations ∧ ¬ addresses christ nations) ∧ ¬ (∀ p g, teachesThrough p g → addresses p g) := by
  have extended := agency christ disciple nations commission testimony
  exact ⟨⟨extended,limit⟩,fun all => limit (all christ nations extended)⟩

/-- III.42.1, arg. 2. The objection takes Romans 15 on preaching where Christ had not been named as the measure of maximal teaching power. Transferring Paul’s preference to Christ requires a uniformity of vocation. -/
theorem pauls_preference_for_an_unreached_field_yields_a_rule_for_every_teacher_only_by_universalizing_his_commission
    {P : Type}
    (paul christ : P)
    (worksAmongUnreached : P → Prop)
    (paulMission : worksAmongUnreached paul)
    (uniformCommission : ∀ p q, worksAmongUnreached p → worksAmongUnreached q) :
    worksAmongUnreached christ := uniformCommission _ _ paulMission

/-- III.42.1, ad 2. The answer regards enabling another to teach as a manifestation of the sender’s power. The conversion of new audiences through the disciples can thus count as a work of the teacher who commissioned them. Aquinas also distinguishes signs, persuasive efficacy, authority and upright conduct. -/
theorem effective_teaching_by_commissioned_disciples_can_display_the_senders_power_even_to_people_previously_unreached
    {P G : Type}
    (christ disciple : P)
    (nations : G)
    (empowers : P → P → Prop)
    (instructs workManifest : P → G → Prop)
    (previouslyUnreached : G → Prop)
    (mission : empowers christ disciple)
    (effect : instructs disciple nations)
    (audience : previouslyUnreached nations)
    (demonstration : ∀ s p g, empowers s p → instructs p g → workManifest s g) :
    ∃ g, previouslyUnreached g ∧ workManifest christ g := ⟨nations,audience,demonstration _ _ _ mission effect⟩

/-- III.42.1, arg. 3. The objector cites the Samaritan and Canaanite women and appeals to the advantage of teaching many. Their particular encounters supply an existential statement. A general mission to every people at that time is a further conclusion. -/
theorem encounters_with_particular_outsiders_prove_an_instance_of_instruction_without_proving_an_indiscriminate_initial_commission
    {P : Type}
    (woman other : P)
    (instructed outsider : P → Prop)
    (received : outsider woman ∧ instructed woman)
    (limit : outsider other ∧ ¬ instructed other) :
    (∃ p, outsider p ∧ instructed p) ∧ ¬ (∀ p, outsider p → instructed p) := ⟨⟨woman,received⟩,fun all => limit.2 (all _ limit.1)⟩

/-- III.42.1, ad 3. Aquinas distinguishes first addressing Israel, broadly commissioning preaching to the nations later, and admitting particular persons earlier on account of faith. These are three different quantifiers and times. The proposition joins the first two through the earlier article reading and adds the particular admission. -/
theorem particular_admission_can_keep_hope_open_without_cancelling_an_initial_priority_of_mission
    {G P : Type}
    (israel nations : G)
    (woman : P)
    (first later : G → Prop)
    (admitted : P → Prop)
    (israelFirst : first israel)
    (extension : later nations)
    (priority : ¬ first nations)
    (particular : admitted woman) :
    ((∃ g, first g) ∧ (∃ g, later g ∧ ¬ first g)) ∧ (∃ p, admitted p) := ⟨Aquinas.Tertia.priority_in_the_proclamation_is_compatible_with_a_later_universal_mission G israel nations first later israelFirst extension priority,⟨woman,particular⟩⟩

/-- III.42.1, s. c.. Aquinas puts Matthew 15:24 beside Romans 10:15. If an authorized preaching mission requires being sent and its initial scope is restricted, formal authorization beyond that first scope does not follow. Individual encounters are treated separately. -/
theorem matthews_initial_restriction_and_pauls_principle_of_sending_bound_the_initial_public_commission
    {G : Type}
    (nations : G)
    (sent initiallyCommissioned : G → Prop)
    (matthew : ¬ sent nations)
    (paul : ∀ g, initiallyCommissioned g → sent g) :
    ¬ initiallyCommissioned nations := fun mission => matthew (paul _ mission)

/-- III.42.2, arg. 1. The objection combines Christ as exemplar with 1 Corinthians 10. It requires equating all offense taken with wrongful offense given by the teacher. -/
theorem a_general_duty_to_avoid_offense_would_exclude_teaching_that_provokes_it_if_every_hostile_reaction_were_an_offense_given
    {A : Type}
    (teaching : A)
    (reaction wrongful suitable : A → Prop)
    (heard : reaction teaching)
    (identification : ∀ a, reaction a → wrongful a)
    (exemplar : ∀ a, suitable a → ¬ wrongful a) :
    ¬ suitable teaching := fun apt => exemplar _ apt (identification _ heard)

/-- III.42.2, ad 1. Aquinas invokes the same Gregorian rule used in II–II.43.7. When removing offense would require abandoning truth, the earlier result excludes that choice. One must still avoid causing a fall through speech or action that is itself wrong. -/
theorem gregorys_condition_on_preserving_truth_excludes_a_duty_to_avoid_every_offense_taken
    {A : Type}
    (withdrawal : A)
    (abandonsTruth preventsOffense mayChoose : A → Prop)
    (price : abandonsTruth withdrawal)
    (advantage : preventsOffense withdrawal)
    (truth : ∀ a, abandonsTruth a → ¬ mayChoose a) :
    (preventsOffense withdrawal ∧ ¬ mayChoose withdrawal) ∧ ¬ (∀ a, preventsOffense a → mayChoose a) := by
  have rule := Aquinas.TruthStewardshipAndOccasionsOfHarmDisputed.gregorys_rule_preserves_truth_even_where_a_hearer_takes_offense_at_it abandonsTruth preventsOffense mayChoose withdrawal price advantage truth
  exact ⟨rule,fun all => rule.2 (all withdrawal rule.1)⟩

/-- III.42.2, arg. 2. The objection reads Luke 11 on the opposition to Jesus and treats interference by those disputants as decisive. It needs a premise connecting this local opposition to the effect on all who hear. -/
theorem opposition_by_some_hearers_defeats_the_whole_work_only_if_their_reaction_fixes_its_effect_for_everyone
    {P : Type}
    (disputant learner : P)
    (opposes benefits : P → Prop)
    (luke : opposes disputant)
    (generalEffect : ∀ p q, opposes p → ¬ benefits q) :
    ¬ benefits learner := generalEffect _ _ luke

/-- III.42.2, ad 2. Aquinas identifies the scribes and Pharisees in this dispute as persons whose opposition influenced the people who heard them. His reply concerns a different audience. If correction makes the fault apparent and reduces the diversion of those hearers, opposition and instructional benefit can coexist. -/
theorem public_correction_can_reduce_the_influence_of_particular_opponents_on_other_hearers
    {P : Type}
    (opponent hearer : P)
    (objects recognizesFault lessDiverted : P → Prop)
    (critics : objects opponent)
    (disclosure : recognizesFault hearer)
    (effect : ∀ p, recognizesFault p → lessDiverted p) :
    (objects opponent ∧ lessDiverted hearer) ∧ ¬ (∀ p q, objects p → ¬ lessDiverted q) := by
  have help := effect hearer disclosure
  exact ⟨⟨critics,help⟩,fun all => all opponent hearer critics help⟩

/-- III.42.2, arg. 3. The objection treats age or office as the sufficient criterion for 1 Timothy 5:1. The restriction on rebuke follows on that reading. -/
theorem applying_pauls_advice_to_every_elder_without_qualification_would_preclude_a_strong_public_correction
    {P : Type}
    (elder : P)
    (senior mayRebuke : P → Prop)
    (standing : senior elder)
    (generalization : ∀ p, senior p → ¬ mayRebuke p) :
    ¬ mayRebuke elder := generalization _ standing

/-- III.42.2, ad 3. Aquinas distinguishes honorable elders from persons using authority for public wrongdoing, comparing Numbers 11 with Daniel 13. Under the stated public qualification, a rebuke can be due in a case where the person is an elder by office. -/
theorem office_and_age_alone_do_not_establish_the_moral_seniority_invoked_in_the_ordinary_rule_of_address
    {P : Type}
    (elder : P)
    (senior abusesOffice publicFault correct : P → Prop)
    (office : senior elder)
    (action : abusesOffice elder ∧ publicFault elder)
    (rule : ∀ p, abusesOffice p → publicFault p → correct p) :
    (senior elder ∧ correct elder) ∧ ¬ (∀ p, senior p → ¬ correct p) := by
  have admonition := rule elder action.1 action.2
  exact ⟨⟨office,admonition⟩,fun all => all elder office admonition⟩

/-- III.42.2, s. c.. The article reads Isaiah 8:14 christologically, with an obstacle or stumbling stone for the two houses. On that reading an adverse response is compatible with the prophetic announcement. The proposition concerns this interpretation rather than a claim about every member of a people. -/
theorem the_prophetic_stumbling_stone_reading_allows_a_negative_reception_of_the_same_one_announced
    {P : Type}
    (christ : P)
    (foretold occasionOfStumbling : P → Prop)
    (isaiah : foretold christ ∧ occasionOfStumbling christ) :
    (∃ p, foretold p ∧ occasionOfStumbling p) ∧ ¬ (∀ p, foretold p → ¬ occasionOfStumbling p) := ⟨⟨christ,isaiah⟩,fun all => all _ isaiah.1 isaiah.2⟩

end Aquinas.TheOrderOfProclamationAndTheGroundOfOffense
