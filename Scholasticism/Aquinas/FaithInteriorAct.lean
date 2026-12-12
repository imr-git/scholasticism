import Scholasticism.Aquinas.FaithCreedsDisputed

namespace Aquinas.FaithInteriorAct

/-- II-II.2.1, co.. Firm assent separates faith from doubting, while absence of manifest vision distinguishes it from scientific knowledge. -/
theorem believing_combines_assent_with_unfinished_inquiry
    {A : Type}
    (assents sees doubts scientific : A → Prop)
    (a : A)
    (belief : assents a ∧ ¬ sees a)
    (unsettled : ∀ x, doubts x → ¬ assents x)
    (evidence : ∀ x, scientific x → sees x) :
    ¬ doubts a ∧ ¬ scientific a := ⟨fun h => unsettled a h belief.1, fun h => belief.2 (evidence a h)⟩

/-- II-II.2.2, co.. The material object, the ground of assent and the end intended by the will give three descriptions of one act. -/
theorem three_descriptions_belong_to_one_act_of_faith
    {A : Type}
    (concernsGod trustsGod tendsToGod : A → Prop)
    (a : A)
    (intellect : concernsGod a ∧ trustsGod a)
    (will : tendsToGod a) :
    ∃ x, concernsGod x ∧ trustsGod x ∧ tendsToGod x := ⟨a, intellect.1, intellect.2, will⟩

/-- II-II.2.3, co.. The disciple approaching a perfection exceeding natural knowledge depends on instruction from a teacher and assents before the end is seen. -/
theorem the_way_to_vision_includes_belief_in_the_divine_teacher
    {A : Type}
    (reachesVision divinelyTaught trustsTeacher : A → Prop)
    (a : A)
    (endAttained : reachesVision a)
    (higherMotion : ∀ x, reachesVision x → divinelyTaught x)
    (learning : ∀ x, divinelyTaught x → trustsTeacher x) :
    trustsTeacher a := learning a (higherMotion a endAttained)

/-- II-II.2.4, co.. A learner who lacks time for natural demonstration can receive a naturally demonstrable truth through divine testimony. -/
theorem testimony_can_make_demonstrable_truths_accessible_to_more_people
    {A : Type}
    (lacksStudy canDemonstrate receives : A → Prop)
    (learner : A)
    (obstacle : lacksStudy learner)
    (limitation : ∀ x, lacksStudy x → ¬ canDemonstrate x)
    (instruction : receives learner) :
    receives learner ∧ ¬ canDemonstrate learner := ⟨instruction, limitation learner obstacle⟩

/-- II-II.2.5, co.. Readiness of assent to all revealed teaching grounds explicit obligation when a particular secondary teaching becomes known as included in the faith. -/
theorem learning_that_a_secondary_truth_is_revealed_changes_its_obligation
    {C : Type}
    (revealed recognized ready explicitDuty : C → Prop)
    (p : C)
    (content : revealed p)
    (disclosure : recognized p)
    (disposition : ∀ x, revealed x → ready x)
    (obligation : ∀ x, recognized x → ready x → explicitDuty x) :
    explicitDuty p := obligation p disclosure (disposition p content)

/-- II-II.2.6, co.. A person charged with explaining the faith must understand material needed for the instruction of others. -/
theorem the_teaching_office_calls_for_more_explicit_knowledge
    {A C : Type}
    (teacher : A → Prop)
    (entrusted mustKnow : A → C → Prop)
    (a : A)
    (p : C)
    (office : teacher a)
    (curriculum : entrusted a p)
    (instruction : ∀ x c, teacher x → entrusted x c → mustKnow x c) :
    mustKnow a p := instruction a p office curriculum

/-- II-II.2.7, co.. From Acts 4 and the principle about what intrinsically belongs to faith, Aquinas places the saving mystery among its principal objects. -/
theorem the_incarnation_is_central_through_its_relation_to_beatitude
    {C : Type}
    (wayToBeatitude primaryObject publiclyProposed : C → Prop)
    (incarnation : C)
    (savingWay : wayToBeatitude incarnation)
    (objectRule : ∀ x, wayToBeatitude x → primaryObject x)
    (proclamation : publiclyProposed incarnation) :
    primaryObject incarnation ∧ publiclyProposed incarnation := ⟨objectRule incarnation savingWay, proclamation⟩

/-- II-II.2.8, co.. Confession of the Son’s incarnation and the Spirit’s work includes distinct divine relations within the object confessed. -/
theorem explicit_christological_faith_involves_trinitarian_content
    {A : Type}
    (explicitChrist confessesSon confessesSpirit trinitarianContent : A → Prop)
    (a : A)
    (faith : explicitChrist a)
    (incarnation : ∀ x, explicitChrist x → confessesSon x ∧ confessesSpirit x)
    (content : ∀ x, confessesSon x → confessesSpirit x → trinitarianContent x) :
    trinitarianContent a := content a (incarnation a faith).1 (incarnation a faith).2

/-- II-II.2.9, co.. Assent commanded by a will freely moved by grace can be referred to God and so satisfy the conditions for merit. -/
theorem the_act_of_faith_can_merit_under_the_motion_of_grace
    {A : Type}
    (freeAssent movedByGrace referredToGod mayMerit : A → Prop)
    (a : A)
    (volition : freeAssent a ∧ movedByGrace a)
    (endOfFaith : referredToGod a)
    (merit : ∀ x, freeAssent x → movedByGrace x → referredToGod x → mayMerit x) :
    mayMerit a := merit a volition.1 volition.2 endOfFaith

/-- II-II.2.10, co.. Reasoning prompted by an already willing faith can express the readiness of the believer. -/
theorem reasons_following_assent_can_manifest_readiness
    {A : Type}
    (followsBelief manifestsReadiness diminishesThroughReluctance : A → Prop)
    (reasoning : A)
    (sequence : followsBelief reasoning)
    (eagerness : ∀ x, followsBelief x → manifestsReadiness x)
    (criterion : ∀ x, manifestsReadiness x → ¬ diminishesThroughReluctance x) :
    ¬ diminishesThroughReluctance reasoning := criterion reasoning (eagerness reasoning sequence)

end Aquinas.FaithInteriorAct
