import Scholasticism.Aquinas.TheScopeOfRemissionAndTheTimeOfBodilyRestoration

namespace Aquinas.ThePositiveGiftsOfBaptismAndTheirPossessionInInfancy

/-- III.69.4, arg. 1. The first objection appeals to the principle that sacramental effects are signified. Its denial of grace as effect also requires the claim that grace is outside the significance of the water. -/
theorem restricting_the_sign_to_the_washing_away_of_a_stain_would_exclude_positive_gifts_only_if_every_effect_must_be_so_signified
    {G : Type}
    (grace : G)
    (effect signified : G → Prop)
    (signRule : ∀ g, effect g → signified g)
    (limitation : ¬ signified grace) :
    ¬ effect grace := fun h => limitation (signRule _ h)

/-- III.69.4, ad 1. Aquinas extends the symbolism from III.69.2. Washing and cooling have two effects as their objects. Clarity supplies the further property for positive gifts. -/
theorem water_signifies_the_splendor_of_grace_through_its_clarity_in_addition_to_cleansing_and_cooling
    {G : Type}
    (cleansing release grace : G)
    (washing cooling clarity signifies : G → Prop)
    (water : washing cleansing ∧ cooling release)
    (washingRule : ∀ g, washing g → signifies g)
    (coolingRule : ∀ g, cooling g → signifies g)
    (different : cleansing ≠ release)
    (clearWater : clarity grace)
    (brightness : ∀ g, clarity g → signifies g) :
    (signifies cleansing ∧ signifies release ∧ cleansing ≠ release) ∧ signifies grace := ⟨Aquinas.TheScopeOfRemissionAndTheTimeOfBodilyRestoration.the_same_water_can_signify_cleansing_and_relief_by_distinct_properties cleansing release washing cooling signifies water washingRule coolingRule different,brightness _ clearWater⟩

/-- III.69.4, arg. 2. Acts 10 presents Cornelius as already devout and God-fearing. Granting the objector’s premise that he possessed grace before baptism defeats the claim that actual baptism must always be the first possession. -/
theorem the_prior_grace_of_cornelius_rules_out_only_an_account_that_one_first_has_grace_at_the_outward_rite
    {P : Type}
    (cornelius : P)
    (baptizedLater hadGraceEarlier : P → Prop)
    (history : baptizedLater cornelius ∧ hadGraceEarlier cornelius) :
    ¬ (∀ p, baptizedLater p → ¬ hadGraceEarlier p) := fun h => h _ history.1 history.2

/-- III.69.4, ad 2. Aquinas interprets Cornelius’s case through his distinction between desire and actual reception. In the proposed comparison the post-baptismal degree is greater and the earlier degree already counts as possession. -/
theorem a_greater_measure_after_reception_is_compatible_with_prior_possession_by_faith_and_desire
    {T D : Type}
    (early later : T)
    (measure : T → D)
    (hasGift : T → Prop)
    (greater : D → D → Prop)
    (prior : hasGift early)
    (increase : greater (measure later) (measure early))
    (strictness : ∀ d, ¬ greater d d) :
    hasGift early ∧ measure early ≠ measure later := ⟨prior,fun he => strictness _ (he ▸ increase)⟩

/-- III.69.4, arg. 3. The objection assumes an undifferentiated measure of habit by the ease and pleasure of action. It infers absence of a virtuous habit from a continuing difficulty. -/
theorem difficulty_with_good_action_would_exclude_infused_virtue_if_every_virtue_guaranteed_unimpeded_exercise
    {P : Type}
    (person : P)
    (habit unhindered : P → Prop)
    (effort : ¬ unhindered person)
    (test : ∀ p, habit p → unhindered p) :
    ¬ habit person := fun h => effort (test _ h)

/-- III.69.4, ad 3. The reply ascribes the remaining difficulty to concupiscence, with its dominion checked. With a present virtue and a continuing contrary inclination, difficulty is compatible with possession of the habit. -/
theorem an_unmastered_inclination_is_distinguished_from_the_existence_of_an_impediment_to_easy_action
    {P : Type}
    (person : P)
    (virtue inclination difficulty dominated : P → Prop)
    (condition : virtue person ∧ inclination person ∧ ¬ dominated person)
    (obstacle : ∀ p, inclination p → difficulty p) :
    (virtue person ∧ difficulty person ∧ ¬ dominated person) ∧ ¬ (∀ p, difficulty p → ¬ virtue p) := ⟨⟨condition.1,obstacle _ condition.2.1,condition.2.2⟩,fun h => h _ (obstacle _ condition.2.1) condition.1⟩

/-- III.69.4, s. c.. Titus 3 connects the washing of regeneration to an abundant outpouring of the Spirit. In the Pauline gloss the outpouring includes an abundance of virtues. Aquinas’s account of influx from the Head yields positive grace and virtue for the incorporated recipient. -/
theorem the_gloss_on_titus_reads_the_abundant_gift_as_positive_virtue_as_well_as_remission
    {P : Type}
    (person : P)
    (member grace virtue : P → Prop)
    (incorporated : member person)
    (influx : ∀ p, member p → grace p ∧ virtue p) :
    grace person ∧ virtue person := Aquinas.Tertia.membership_in_the_head_communicates_grace_and_virtues P person member grace virtue incorporated influx

/-- III.69.5, arg. 1. The objection combines Mark 16 on faith and Ephesians 3 on Christ dwelling in the heart. The presence of mental incorporation in the believing adult excludes first mental incorporation at actual reception. The claim about another mode needs further argument. -/
theorem prior_incorporation_through_faith_excludes_a_later_incorporation_only_if_the_mode_is_the_same
    {P : Type}
    (believer : P)
    (priorUnion firstUnionAtRite : P → Prop)
    (faith : priorUnion believer)
    (firstTime : ∀ p, firstUnionAtRite p → ¬ priorUnion p) :
    ¬ firstUnionAtRite believer := fun h => firstTime _ h faith

/-- III.69.5, ad 1. Aquinas calls the addition bodily in the qualified sense of reception of a visible sacrament. The inward relation already involved a purpose to receive it. Purpose prior to its execution witnesses the two modes at different times. -/
theorem a_visible_sign_of_incorporation_can_be_added_to_the_adults_prior_inward_union_by_faith
    {T : Type}
    (before after : T)
    (inward purpose visible : T → Prop)
    (faith : inward before)
    (orientation : ∀ t, inward t → purpose t)
    (history : ¬ visible before ∧ visible after) :
    (purpose before ∧ ¬ visible before) ∧ visible after ∧ before ≠ after := ⟨⟨orientation _ faith,history.1⟩,history.2,fun he => history.1 (he ▸ history.2)⟩

/-- III.69.5, arg. 2. The objection cites Ephesians 3 on the teacher’s illumination. If every illumination were the catechetical instruction already complete, there would be none of this same kind attributable anew to baptism. -/
theorem the_time_of_catechesis_excludes_a_later_illumination_only_if_instruction_exhausts_the_senses_of_illumination
    {E : Type}
    (atBaptism : E)
    (firstCatechesis illumination : E → Prop)
    (already : ¬ firstCatechesis atBaptism)
    (exhaustive : ∀ e, illumination e → firstCatechesis e) :
    ¬ illumination atBaptism := fun h => already (exhaustive _ h)

/-- III.69.5, ad 2. The minister teaches externally and God prepares the heart to receive truth, a distinction Aquinas joins to John 6. The two relations have a common learner while preserving the different agents. -/
theorem external_teaching_and_gods_preparation_of_the_learner_have_different_agents_and_can_reach_the_same_learner
    {A P : Type}
    (teacher god : A)
    (learner : P)
    (teaches prepares : A → P → Prop)
    (catechesis : teaches teacher learner)
    (preparation : prepares god learner)
    (limitation : ¬ prepares teacher learner) :
    (teaches teacher learner ∧ prepares god learner) ∧ teacher ≠ god := ⟨⟨catechesis,preparation⟩,fun he => limitation (he ▸ preparation)⟩

/-- III.69.5, arg. 3. The objection understands fruitfulness as active generation and regeneration as reception. On its premise separating agent and recipient with respect to that same act, the recipient cannot be its agent. The reply assigns the fruit another object. -/
theorem a_recipient_of_regeneration_is_not_thereby_the_agent_who_begets_that_same_spiritual_birth
    {P : Type}
    (recipient : P)
    (regenerated begetsOwnRebirth : P → Prop)
    (reception : regenerated recipient)
    (roles : ∀ p, regenerated p → ¬ begetsOwnRebirth p) :
    ¬ begetsOwnRebirth recipient := roles _ reception

/-- III.69.5, ad 3. Aquinas reads 1 Corinthians 4 as begetting others by evangelization. Producing good works is possible in one who has not begotten another believer. The model thus supplies the distinction by an instance. -/
theorem the_fruitfulness_of_good_works_has_a_different_object_from_pauls_begetting_others_through_the_gospel
    {P : Type}
    (person : P)
    (works begetsOthers fruitfulInWorks : P → Prop)
    (caseGiven : works person ∧ ¬ begetsOthers person)
    (sense : ∀ p, works p → fruitfulInWorks p) :
    fruitfulInWorks person ∧ ¬ (∀ p, fruitfulInWorks p → begetsOthers p) := ⟨sense _ caseGiven.1,fun h => caseGiven.2 (h _ (sense _ caseGiven.1))⟩

/-- III.69.5, s. c.. Augustine supplies incorporation, Dionysius the name illumination, and the Psalter gloss an end to sterility. The natural head analogy explains why one membership carries both intellectual recognition and disposition to act. -/
theorem the_three_authorities_on_membership_illumination_and_fruitfulness_are_connected_by_the_influx_from_the_head
    {P : Type}
    (person : P)
    (joined illumined disposed : P → Prop)
    (member : joined person)
    (head : ∀ p, joined p → illumined p ∧ disposed p) :
    joined person ∧ illumined person ∧ disposed person := ⟨member,Aquinas.Tertia.participation_in_the_head_has_an_intellectual_and_an_operative_fruit P person joined illumined disposed member head⟩

/-- III.69.6, arg. 1. The objection assumes that having faith requires presently believing voluntarily. Applied to a child lacking use of the will, the claim would exclude a gift for which that faith is required. -/
theorem identifying_faith_and_charity_with_their_present_voluntary_acts_would_exclude_them_in_infancy
    {P : Type}
    (child : P)
    (gift faith act : P → Prop)
    (infancy : ¬ act child)
    (requiresFaith : ∀ p, gift p → faith p)
    (actTest : ∀ p, faith p → act p) :
    ¬ gift child := fun h => infancy (actTest _ (requiresFaith _ h))

/-- III.69.6, ad 1. The response assigns habits to a faculty and actual belief and charity to its exercise. It uses a distinction reported in Lombard IV.4 c.7 between a gift possessed and its use on reaching maturity. Aquinas argues positively for present possession. -/
theorem the_power_of_will_can_be_the_subject_of_a_gift_before_the_child_can_exercise_it
    {P : Type}
    (child : P)
    (gift mature exercises : P → Prop)
    (endowment : gift child)
    (infancy : ¬ mature child)
    (will : ∀ p, exercises p → mature p) :
    gift child ∧ ¬ (∀ p, gift p → exercises p) := Lombard.possession_of_a_gift_in_infancy_can_precede_its_free_exercise child gift mature exercises endowment infancy will

/-- III.69.6, arg. 2. The objection applies Augustine’s Johannine exposition of the conversion of the ungodly to everyone. Assuming actual cooperation is required in every subject, chronological incapacity excludes justification. -/
theorem the_augustinian_rule_about_personal_cooperation_would_exclude_the_infant_if_its_domain_were_unrestricted
    {P : Type}
    (child : P)
    (cooperates justified : P → Prop)
    (infancy : ¬ cooperates child)
    (extension : ∀ p, justified p → cooperates p) :
    ¬ justified child := fun h => infancy (extension _ h)

/-- III.69.6, ad 2. Aquinas restricts the admonition of Augustine’s tractate on 1 John to those able to choose. He also cites the letter to Dardanus concerning uncomprehending physical resistance. The outward movement is consistent with absence of responsible rejection. -/
theorem an_infants_physical_resistance_without_understanding_does_not_satisfy_the_condition_for_imputable_refusal
    {P : Type}
    (child : P)
    (resists understands refuses : P → Prop)
    (movement : resists child)
    (age : ¬ understands child)
    (imputation : ∀ p, refuses p → understands p) :
    resists child ∧ ¬ refuses child := ⟨movement,fun h => age (imputation _ h)⟩

/-- III.69.6, arg. 3. The objection invokes Romans 4:5 about believing in the one who justifies. Under a reading which requires a present personal act at the moment of justification, the infant would fail the assumed condition. -/
theorem requiring_each_justified_person_to_exercise_pauls_act_of_belief_personally_would_rule_out_the_child
    {P : Type}
    (child : P)
    (acts justified : P → Prop)
    (infancy : ¬ acts child)
    (personalReading : ∀ p, justified p → acts p) :
    ¬ justified child := fun h => infancy (personalReading _ h)

/-- III.69.6, ad 3. Augustine depicts the Church as lending feet, heart and tongue to the child. Aquinas applies III.68.9 on sacramental profession and refers the efficacy to the faith communicated through the Church. -/
theorem the_churchs_profession_can_ground_the_childs_sacramental_designation_while_the_child_is_unable_to_profess
    {P : Type}
    (child : P)
    (sign calledFaithful personallyBelieves : P → Prop)
    (received : sign child)
    (infancy : ¬ personallyBelieves child)
    (designation : ∀ p, sign p → calledFaithful p) :
    calledFaithful child ∧ ¬ (∀ p, calledFaithful p → personallyBelieves p) := Aquinas.TheRecipientsIntentionFaithAndTheChurchsProfession.a_child_can_be_called_faithful_through_the_churchs_profession_without_a_present_personal_act child sign calledFaithful personallyBelieves received infancy designation

/-- III.69.6, arg. 4. The fourth objection assumes that the spiritual effect requires an offerer personally intending that effect. The inference from a merely bodily motive exhibits the assumed dependence. -/
theorem an_offerer_seeking_bodily_health_would_block_the_childs_spiritual_fruit_if_the_offerers_aim_were_always_necessary
    {P : Type}
    (child : P)
    (presenterAimsAtGrace receivesGrace : P → Prop)
    (motive : ¬ presenterAimsAtGrace child)
    (necessity : ∀ p, receivesGrace p → presenterAimsAtGrace p) :
    ¬ receivesGrace child := fun h => motive (necessity _ h)

/-- III.69.6, ad 4. Augustine’s letter to Boniface distinguishes the purpose of particular presenters seeking bodily health from the Church’s presentation. Aquinas appeals to the principle about consent to another’s fault. The proof denies imputation to the child in that respect. -/
theorem the_presenters_misdirected_aim_is_not_imputed_to_the_child_who_did_not_consent_to_it
    {P : Type}
    (child : P)
    (presenterSeeksHealth consents imputable : P → Prop)
    (motive : presenterSeeksHealth child)
    (age : ¬ consents child)
    (transfer : ∀ p, imputable p → consents p) :
    presenterSeeksHealth child ∧ ¬ imputable child := ⟨motive,fun h => age (transfer _ h)⟩

/-- III.69.6, s. c.. The Enchiridion includes children in the Romans 6 comparison of burial and rising. Aquinas adds an interpretive premise about the conditions of the new life, which gives the two positive gifts together. -/
theorem augustines_inclusion_of_infants_in_pauls_newness_of_life_carries_the_positive_conditions_of_that_life
    {P : Type}
    (child : P)
    (diesToOld newLife grace virtue : P → Prop)
    (baptism : diesToOld child)
    (reading : ∀ p, diesToOld p → newLife p)
    (characterOfLife : ∀ p, newLife p → grace p ∧ virtue p) :
    newLife child ∧ grace child ∧ virtue child := ⟨reading _ baptism,characterOfLife _ (reading _ baptism)⟩

/-- III.69.6, co.. Aquinas gives a second reason alongside incorporation into the Head. If grace is necessary to eternal life and baptism can avail this child who dies before maturity, postponing every gift of grace until mature exercise is impossible. -/
theorem postponing_all_grace_to_adulthood_would_exclude_the_promised_end_of_a_baptized_child_who_dies_before_maturity
    {P : Type}
    (child : P)
    (mature grace attainsLife : P → Prop)
    (age : ¬ mature child)
    (promise : attainsLife child)
    (necessary : ∀ p, attainsLife p → grace p) :
    grace child ∧ ¬ (∀ p, grace p → mature p) := ⟨necessary _ promise,fun h => age (h _ (necessary _ promise))⟩

end Aquinas.ThePositiveGiftsOfBaptismAndTheirPossessionInInfancy
