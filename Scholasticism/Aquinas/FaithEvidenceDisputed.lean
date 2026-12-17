import Scholasticism.Aquinas.FaithObjectsDisputed

namespace Aquinas.FaithEvidenceDisputed

/-- II-II.1.4, arg. 1. The objection reads John 20 as attributing sight and belief to Thomas on one occasion. -/
theorem the_words_to_thomas_supply_a_case_of_seeing_and_believing
    {A : Type}
    (sees believes : A → Prop)
    (thomas : A)
    (sight : sees thomas)
    (confession : believes thomas) :
    ∃ a, sees a ∧ believes a := ⟨thomas, sight, confession⟩

/-- II-II.1.4, arg. 2. The text about seeing through a mirror describes present cognition in the language of vision. -/
theorem seeing_in_a_mirror_supplies_a_broader_use_of_vision
    {A : Type}
    (throughMirror calledVision presentFaith : A → Prop)
    (cognition : A)
    (reading : presentFaith cognition ∧ throughMirror cognition)
    (name : ∀ x, throughMirror x → calledVision x) :
    presentFaith cognition ∧ calledVision cognition := ⟨reading.1, name cognition reading.2⟩

/-- II-II.1.4, arg. 3. The objection draws the consequence of calling faith a spiritual light if illumination entails seeing. -/
theorem light_suggests_a_power_to_see
    {A : Type}
    (spiritualLight illuminates sees : A → Prop)
    (faith : A)
    (light : spiritualLight faith)
    (office : ∀ x, spiritualLight x → illuminates x)
    (analogy : ∀ x, illuminates x → sees x) :
    sees faith := analogy faith (office faith light)

/-- II-II.1.4, arg. 4. Taking sight as a general name for sensation, hearing the proclaimed word can count as seeing in that extended sense. -/
theorem the_general_name_of_seeing_extends_to_hearing
    {A : Type}
    (heard sensed seenBroadly : A → Prop)
    (proclamation : A)
    (hearing : heard proclamation)
    (faculty : ∀ x, heard x → sensed x)
    (terminology : ∀ x, sensed x → seenBroadly x) :
    seenBroadly proclamation := terminology proclamation (faculty proclamation hearing)

/-- II-II.1.4, s. c.. On the reading of Hebrews 11, a thing that appears to the believer under the relevant description cannot be an object of faith under it. -/
theorem hebrews_attributes_faith_to_things_that_do_not_appear
    {C : Type}
    (believed appears : C → Prop)
    (p : C)
    (scripture : ∀ c, believed c → ¬ appears c)
    (manifest : appears p) :
    ¬ believed p := fun h => scripture p h manifest

/-- II-II.1.4, ad 1. Sight and faith can belong to Thomas with different material contents, consistent with the knower-relative exclusion. -/
theorem thomas_saw_humanity_and_confessed_divinity
    {C : Type}
    (sees believes : C → Prop)
    (humanity divinity : C)
    (sight : sees humanity)
    (confession : believes divinity)
    (exclusion : ∀ x, sees x → ¬ believes x) :
    humanity ≠ divinity := fun h => exclusion divinity (h ▸ sight) confession

/-- II-II.1.4, ad 2. A sign can make the credibility of a teaching apparent while the particular truth taught remains unseen. -/
theorem evidence_of_credibility_differs_from_sight_of_content
    {C : Type}
    (confirmedBySign evidentlyCredible directlySeen : C → Prop)
    (p : C)
    (sign : confirmedBySign p)
    (testimony : ∀ c, confirmedBySign c → evidentlyCredible c)
    (unseen : ¬ directlySeen p) :
    evidentlyCredible p ∧ ¬ directlySeen p := ⟨testimony p sign, unseen⟩

/-- II-II.1.4, ad 3. Seeing what suits a habit means a disposition to assent to fitting contents of faith. -/
theorem the_light_of_faith_disposes_assent
    {C : Type}
    (fitsFaith disposedToAssent unsuitable : C → Prop)
    (p q : C)
    (fit : fitsFaith p)
    (mismatch : unsuitable q)
    (habit : ∀ c, fitsFaith c → disposedToAssent c)
    (refusal : ∀ c, unsuitable c → ¬ disposedToAssent c) :
    disposedToAssent p ∧ ¬ disposedToAssent q := ⟨habit p fit, refusal q mismatch⟩

/-- II-II.1.4, ad 4. Sensation bears on a spoken sign while an invisible thing can be that sign’s referent. -/
theorem hearing_words_does_not_make_the_signified_thing_seen
    {W O : Type}
    (heard : W → Prop)
    (signifies : W → O → Prop)
    (seen : O → Prop)
    (w : W)
    (obj : O)
    (testimony : heard w)
    (meaning : signifies w obj)
    (mystery : ¬ seen obj) :
    ¬ (∀ word thing, heard word → signifies word thing → seen thing) := fun h => mystery (h w obj testimony meaning)

/-- II-II.1.5, arg. 1. A binary division between knowledge and ignorance would put anything believed but not ignored on the side of knowledge. -/
theorem the_objector_opposes_knowledge_to_ignorance
    {C : Type}
    (known ignored : C → Prop)
    (p : C)
    (division : known p ∨ ignored p)
    (believer : ¬ ignored p) :
    known p := division.resolve_right believer

/-- II-II.1.5, arg. 2. If every reason offered for a teaching demonstrated it, an author’s reasons for an article would yield scientific knowledge. -/
theorem the_use_of_reasons_suggests_scientific_knowledge
    {C : Type}
    (argued demonstrated known : C → Prop)
    (p : C)
    (argument : argued p)
    (suppressed : ∀ x, argued x → demonstrated x)
    (science : ∀ x, demonstrated x → known x) :
    known p := science p (suppressed p argument)

/-- II-II.1.5, arg. 3. The existence or unity of God can be demonstrated and also appear in what is handed on for belief. -/
theorem a_demonstrated_preamble_can_be_numbered_among_beliefs
    {C : Type}
    (proposed demonstrated known : C → Prop)
    (p : C)
    (teaching : proposed p)
    (proofOfPreamble : demonstrated p)
    (science : ∀ x, demonstrated x → known x) :
    ∃ x, proposed x ∧ known x := ⟨p, teaching, science p proofOfPreamble⟩

/-- II-II.1.5, arg. 4. The objector infers compatibility of faith and science from that of opinion and science together with a closeness assumption. -/
theorem the_argument_from_opinion_requires_a_comparability_premise
    {D : Type}
    (canCoincideWithScience : D → Prop)
    (noFurther : D → D → Prop)
    (faith opinion : D)
    (opinionCase : canCoincideWithScience opinion)
    (proximity : noFurther faith opinion)
    (analogy : ∀ x y, noFurther x y → canCoincideWithScience y → canCoincideWithScience x) :
    canCoincideWithScience faith := analogy faith opinion proximity opinionCase

/-- II-II.1.5, s. c.. What is scientifically known has manifest recognition while faith is excluded under that same evidential relation. -/
theorem gregory_distinguishes_manifest_recognition_from_faith
    {C : Type}
    (known manifest believed : C → Prop)
    (p : C)
    (science : known p)
    (recognition : ∀ x, known x → manifest x)
    (distinction : ∀ x, manifest x → ¬ believed x) :
    ¬ believed p := distinction p (recognition p science)

/-- II-II.1.5, ad 1. The person of faith can recognize that a teaching is believable while lacking a demonstration of its contents. -/
theorem knowledge_of_credibility_lies_between_ignorance_and_demonstration
    {C : Type}
    (credible utterlyIgnored demonstrated : C → Prop)
    (p : C)
    (light : credible p)
    (notice : ∀ x, credible x → ¬ utterlyIgnored x)
    (absence : ¬ demonstrated p) :
    ¬ utterlyIgnored p ∧ ¬ demonstrated p := ⟨notice p light, absence⟩

/-- II-II.1.5, ad 2. A conclusion derived from revealed premises can be established for the believer who grants them, irrespective of their being naturally self-evident. -/
theorem revealed_premises_support_theological_deduction
    {A C : Type}
    (grants : A → C → Prop)
    (entails : C → C → Prop)
    (warranted : A → C → Prop)
    (believer : A)
    (scripture conclusion : C)
    (faith : grants believer scripture)
    (deduction : entails scripture conclusion)
    (consequence : ∀ a p q, grants a p → entails p q → warranted a q) :
    warranted believer conclusion := consequence believer scripture conclusion faith deduction

/-- II-II.1.5, ad 3. A proposition demonstrable in itself may be proposed for belief to a person lacking its demonstration. -/
theorem a_preamble_can_be_known_by_one_and_received_on_testimony_by_another
    {A : Type}
    (possessesProof acceptsTestimony : A → Prop)
    (philosopher learner : A)
    (demonstration : possessesProof philosopher)
    (faith : acceptsTestimony learner ∧ ¬ possessesProof learner) :
    philosopher ≠ learner ∧ acceptsTestimony learner := ⟨fun h => faith.2 (h ▸ demonstration), faith.1⟩

/-- II-II.1.5, ad 4. One person can know something demonstratively about God and believe a different claim about the same subject. -/
theorem distinct_propositions_about_one_thing_allow_science_and_faith
    {C O : Type}
    (topic : C → O)
    (known believed : C → Prop)
    (p q : C)
    (subjectMatter : topic p = topic q)
    (reason : known p)
    (faith : believed q)
    (separation : ∀ c, known c → ¬ believed c) :
    topic p = topic q ∧ p ≠ q := ⟨subjectMatter, fun h => separation q (h ▸ reason) faith⟩

/-- II-II.1.6, arg. 1. The objection would defeat the finite list if every scriptural item required a distinct enumerated article. -/
theorem counting_every_scriptural_detail_would_challenge_a_fixed_list
    {C : Type}
    (scriptural listed : C → Prop)
    (detail : C)
    (textual : scriptural detail)
    (outsideList : ¬ listed detail) :
    ¬ (∀ c, scriptural c → listed c) := fun h => outsideList (h detail textual)

/-- II-II.1.6, arg. 2. An attempt to distinguish articles by type of divine authority alone fails when their formal ground is one. -/
theorem one_formal_ground_does_not_divide_material_objects
    {C G : Type}
    (ground : C → G)
    (firstTruth : G)
    (p q : C)
    (first : ground p = firstTruth)
    (second : ground q = firstTruth) :
    ground p = ground q := first.trans second.symm

/-- II-II.1.6, arg. 3. Taking the constraining sense of article as compulsion would conflict with Augustine’s account of willing assent. -/
theorem voluntary_belief_excludes_coercive_constraint
    {A : Type}
    (believes willing compelled : A → Prop)
    (a : A)
    (act : believes a)
    (assent : ∀ x, believes x → willing x)
    (coercion : ∀ x, compelled x → ¬ willing x) :
    ¬ compelled a := fun h => coercion a h (assent a act)

/-- II-II.1.6, s. c.. Isidore’s account of an article concerns our differentiated perception of what is one in God. -/
theorem distinct_human_apprehensions_can_reach_one_divine_reality
    {C O : Type}
    (referent : C → O)
    (p q : C)
    (truth : O)
    (different : p ≠ q)
    (first : referent p = truth)
    (second : referent q = truth) :
    p ≠ q ∧ referent p = referent q := ⟨different, first.trans second.symm⟩

/-- II-II.1.6, ad 1. A narrative detail can illustrate a central truth without requiring its own principal article. -/
theorem secondary_scriptural_matters_can_serve_primary_articles
    {C : Type}
    (illustrates : C → C → Prop)
    (primaryArticle secondary : C → Prop)
    (detail article : C)
    (exposition : illustrates detail article)
    (subordinate : secondary detail)
    (order : ∀ x, secondary x → ¬ primaryArticle x) :
    illustrates detail article ∧ ¬ primaryArticle detail := ⟨exposition, order detail subordinate⟩

/-- II-II.1.6, ad 2. The unity of the First Truth can coexist with different cognitive difficulties for a human believer. -/
theorem articles_can_differ_for_us_under_one_formal_authority
    {C G D : Type}
    (ground : C → G)
    (difficulty : C → D)
    (p q : C)
    (source : ground p = ground q)
    (obstacles : difficulty p ≠ difficulty q) :
    ¬ (∀ x y, ground x = ground y → difficulty x = difficulty y) := fun h => obstacles (h p q source)

/-- II-II.1.6, ad 3. A free act can remain necessary as a means of approaching the end while being free from coercion. -/
theorem necessity_for_an_end_is_compatible_with_free_assent
    {A : Type}
    (reachesEnd believes coerced : A → Prop)
    (a : A)
    (endSought : reachesEnd a)
    (requirement : ∀ x, reachesEnd x → believes x)
    (liberty : ¬ coerced a) :
    believes a ∧ ¬ coerced a := ⟨requirement a endSought, liberty⟩

end Aquinas.FaithEvidenceDisputed
