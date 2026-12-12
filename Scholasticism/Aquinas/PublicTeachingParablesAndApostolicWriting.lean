import Scholasticism.Aquinas.MoralNewLaw
import Scholasticism.Aquinas.TheOrderOfProclamationAndTheGroundOfOffense

namespace Aquinas.PublicTeachingParablesAndApostolicWriting

/-- III.42.3, arg. 1. The objection adduces private instruction and the saying from ear to rooftops. One private occasion defeats a claim that literally every saying was delivered to the entire multitude, leaving its intended eventual audience undecided. -/
theorem the_private_location_of_a_discourse_does_not_establish_a_permanent_intention_to_hide_it
    {E : Type}
    (supper : E)
    (teaching wholeCrowd : E → Prop)
    (occasion : teaching supper ∧ ¬ wholeCrowd supper) :
    ¬ (∀ e, teaching e → wholeCrowd e) := fun all => occasion.2 (all supper occasion.1)

/-- III.42.3, ad 1. Jerome’s reading makes the original region small in comparison with the apostles’ worldwide task. Hilary takes darkness relative to unbelieving hearers. On the first account the smaller and the larger distributions concern different times. -/
theorem the_same_teaching_can_be_restricted_in_its_first_geographical_range_and_open_in_its_final_commission
    {P : Type}
    (disciple foreignHearer : P)
    (initiallyHears laterHears : P → Prop)
    (localTeaching : initiallyHears disciple)
    (distance : ¬ initiallyHears foreignHearer)
    (publication : laterHears foreignHearer) :
    (∃ p, initiallyHears p) ∧ (∃ p, laterHears p ∧ ¬ initiallyHears p) ∧ ¬ (∀ p, laterHears p → initiallyHears p) := ⟨⟨disciple,localTeaching⟩,⟨foreignHearer,publication,distance⟩,fun all => distance (all _ publication)⟩

/-- III.42.3, arg. 2. The objection applies 1 Corinthians 2 to the depth of Christ’s wisdom and the crowd’s readiness. Where understanding a particular depth requires readiness, the unready hearer cannot yet understand it. A separate premise would be needed to exclude audible instruction. -/
theorem a_restriction_on_deep_instruction_requires_a_distinction_between_audibility_and_understanding
    {P : Type}
    (hearer : P)
    (ready understands : P → Prop)
    (audience : ¬ ready hearer)
    (depth : ∀ p, understands p → ready p) :
    ¬ understands hearer := fun h => audience (depth _ h)

/-- III.42.3, ad 2. John 16:12 leaves some matters unstated even to the disciples. Augustine distinguishes many hearing from everybody understanding. The model supplies something publicly said yet misunderstood and something else held back, so the scopes cannot be interchanged. -/
theorem johns_saying_about_what_the_disciples_cannot_yet_bear_limits_the_material_shared_independently_of_the_audibility_of_what_is_given
    {C : Type}
    (offered reserved : C)
    (spoken understood : C → Prop)
    (hearing : spoken offered ∧ ¬ understood offered)
    (notYet : ¬ spoken reserved) :
    ((∃ c, spoken c ∧ ¬ understood c) ∧ ¬ (∀ c, spoken c)) ∧ offered ≠ reserved := ⟨⟨⟨offered,hearing⟩,fun all => notYet (all reserved)⟩,fun eq => notYet (eq ▸ hearing.1)⟩

/-- III.42.3, arg. 3. The objector identifies the obscurity of words with silence and applies the identification to the parables of Matthew 13. The negative conclusion requires a premise excluding any communicative value in a veiled utterance. -/
theorem equating_parable_with_silence_requires_treating_partial_communication_as_no_disclosure
    {C : Type}
    (parable : C)
    (figurative heardTeaching : C → Prop)
    (matthew : figurative parable)
    (equivalenceToSilence : ∀ c, figurative c → ¬ heardTeaching c) :
    ¬ heardTeaching parable := fun h => equivalenceToSilence _ matthew h

/-- III.42.3, ad 3. Augustine reads Matthew’s formula as saying that almost every discourse included figurative matter. This leaves open a plain saying within one of those discourses. Chrysostom’s alternative narrows the formula to the occasion in question. -/
theorem a_discourse_containing_a_parable_can_still_include_a_plain_statement
    {D S : Type}
    (discourse : D)
    (figure plain : S)
    (occurs : S → D → Prop)
    (figurative : S → Prop)
    (mixed : occurs figure discourse ∧ occurs plain discourse)
    (descriptions : figurative figure ∧ ¬ figurative plain) :
    (∃ s, occurs s discourse ∧ figurative s) ∧ ¬ (∀ s, occurs s discourse → figurative s) := ⟨⟨figure,mixed.1,descriptions.1⟩,fun all => descriptions.2 (all plain mixed.2)⟩

/-- III.42.3, s. c.. The article appeals to John 18:20. In Aquinas’s reading the declaration establishes publicly communicated instruction and excludes intending a clandestine doctrine. Understanding every subject taught is a separate property. -/
theorem johns_public_teaching_witness_denies_a_secret_intent_without_requiring_every_hearer_to_know_every_mystery
    {D : Type}
    (instruction : D)
    (openlyOffered intendedSecret : D → Prop)
    (john : openlyOffered instruction ∧ ¬ intendedSecret instruction) :
    ∃ d, openlyOffered d ∧ ¬ intendedSecret d := ⟨instruction,john⟩

/-- III.42.4, arg. 1. The objection combines the preservative purpose of writing with Luke 21 on words that endure. It relies on making the speaker’s own handwriting essential to every lasting transmission. -/
theorem an_everlasting_word_requires_the_teachers_own_writing_only_if_its_transmission_depends_on_an_autograph
    {C : Type}
    (doctrine : C)
    (endures autograph : C → Prop)
    (luke : endures doctrine)
    (dependence : ∀ c, endures c → autograph c) :
    autograph doctrine := dependence _ luke

/-- III.42.4, ad 1. Augustine, Harmony I.35.54, uses the head and members to distinguish the authority directing a written testimony from its execution. The route through a disciple established earlier in this article yields the chain to a reader. The additional condition of authorization explains attribution to its source. -/
theorem the_disciples_can_write_what_the_head_commands_without_personal_handwriting_by_christ
    {P : Type}
    (christ disciple reader : P)
    (teaches writesFor commissions attributable : P → P → Prop)
    (teaching : teaches christ disciple)
    (writing : writesFor disciple reader)
    (direction : commissions christ disciple)
    (agency : ∀ p d r, commissions p d → writesFor d r → attributable p r) :
    (∃ d, teaches christ d ∧ writesFor d reader) ∧ attributable christ reader := ⟨Aquinas.Tertia.a_teacher_can_reach_later_readers_through_the_writing_of_disciples P christ disciple reader teaches writesFor teaching writing,agency _ _ _ direction writing⟩

/-- III.42.4, arg. 2. The objection combines Hebrews 10 and Exodus 24. If fulfillment reproduced the outward inscription as well as what was signified, writing on tablets would yield the proposed conclusion. The reply instead distinguishes their respective manners of inscription. -/
theorem the_written_tablets_would_require_a_new_autograph_only_if_fulfillment_preserved_every_feature_of_the_figure
    {L : Type}
    (old newLaw : L)
    (outwardlyWritten : L → Prop)
    (figures : L → L → Prop)
    (exodus : outwardlyWritten old)
    (hebrews : figures old newLaw)
    (transfer : ∀ x y, figures x y → outwardlyWritten x → outwardlyWritten y) :
    outwardlyWritten newLaw := transfer _ _ hebrews exodus

/-- III.42.4, ad 2. Second Corinthians 3 supplies the contrast of stone and hearts. The rule from I–II.106.1 identifies what gives life as principal and places the instruction preparing its use in a secondary role. The existence of a written Gospel is compatible with this order. -/
theorem the_new_laws_principal_inward_inscription_leaves_a_secondary_office_for_written_teaching
    {E : Type}
    (grace writing : E)
    (givesLife prepares principal secondary inscribedOnHeart : E → Prop)
    (interior : givesLife grace)
    (teaching : prepares writing)
    (efficacy : ∀ e, givesLife e → principal e)
    (guidance : ∀ e, prepares e → secondary e)
    (paul : inscribedOnHeart grace) :
    (principal grace ∧ secondary writing) ∧ inscribedOnHeart grace := ⟨Aquinas.MoralNewLaw.the_principal_element_of_the_new_law_is_inward givesLife prepares principal secondary grace writing interior teaching efficacy guidance,paul⟩

/-- III.42.4, arg. 3. The objector reports people who accept Christ as wise while alleging that his disciples magnified his claims. Their announced preference for a direct writing would remove the difficulty only if its availability sufficed to secure their assent. -/
theorem preferring_the_teachers_own_writing_is_epistemically_decisive_only_if_the_objectors_would_accept_it
    {P : Type}
    (critic : P)
    (acceptsAutograph acceptsWitness persuaded : P → Prop)
    (preference : acceptsAutograph critic ∧ ¬ acceptsWitness critic)
    (condition : ∀ p, acceptsAutograph p → persuaded p) :
    persuaded critic ∧ ¬ acceptsWitness critic := ⟨condition _ preference.1,preference.2⟩

/-- III.42.4, ad 3. The reply concerns the particular critics who attributed the miracles to magic. If that suspicion includes distrust of Christ’s own testimony, providing his writing need not produce assent. The argument does not concern anyone merely requesting a more immediate witness. -/
theorem suspicion_of_the_teacher_himself_undermines_the_claim_that_an_autograph_would_necessarily_secure_assent
    {P : Type}
    (critic : P)
    (distrustsTeacher receivesAutograph persuaded : P → Prop)
    (suspicion : distrustsTeacher critic)
    (counterfactual : receivesAutograph critic)
    (refusal : ∀ p, distrustsTeacher p → ¬ persuaded p) :
    ¬ (∀ p, receivesAutograph p → persuaded p) := fun sufficiency => refusal _ suspicion (sufficiency _ counterfactual)

/-- III.42.4, s. c.. Aquinas’s claim concerns extant books in the canon. No manuscript by the historical Jesus is posited. The quantifier is limited to canonical books and does not by itself decide every claim about a lost or apocryphal writing. -/
theorem the_absence_of_an_autograph_in_the_canon_excludes_a_canonical_counterexample_to_the_articles_bibliographical_claim
    {B : Type}
    (canonical pennedByChrist : B → Prop)
    (canon : ∀ b, canonical b → ¬ pennedByChrist b) :
    ¬ (∃ b, canonical b ∧ pennedByChrist b) := fun ⟨b,inCanon,byChrist⟩ => canon b inCanon byChrist

end Aquinas.PublicTeachingParablesAndApostolicWriting
