import Scholasticism.Aquinas.FaithArticlesDisputed

namespace Aquinas.FaithCreedsDisputed

/-- II-II.1.9, arg. 1. The objection appeals to the prohibition against adding to Scripture and treats the creed as if it were a new addition. -/
theorem a_new_creed_would_be_excluded_if_it_added_another_faith
    {C : Type}
    (addsToRule forbidden : C → Prop)
    (creed : C)
    (allegation : addsToRule creed)
    (scripturalLimit : ∀ c, addsToRule c → forbidden c) :
    forbidden creed := scripturalLimit creed allegation

/-- II-II.1.9, arg. 2. The inference from Ephesians 4 to a single text requires uniqueness of expression for every content. -/
theorem one_faith_gives_one_formula_only_if_expression_is_unique
    {F C : Type}
    (content : F → C)
    (a b : F)
    (oneFaith : content a = content b)
    (uniqueFormula : ∀ x y, content x = content y → x = y) :
    a = b := uniqueFormula a b oneFaith

/-- II-II.1.9, arg. 3. The objection concerns a believer lacking charity if the first-person words are taken as a report of each speaker’s own condition. -/
theorem a_common_profession_can_exceed_an_individuals_formation
    {A : Type}
    (professes hasCharity : A → Prop)
    (speaker : A)
    (formula : professes speaker)
    (unformed : ¬ hasCharity speaker) :
    ¬ (∀ a, professes a → hasCharity a) := fun h => unformed (h speaker formula)

/-- II-II.1.9, arg. 4. The descent ad inferos is already an article although it lacks an explicit restatement in the creed of the Fathers. -/
theorem omission_of_a_known_article_challenges_exhaustive_restating
    {C : Type}
    (article repeatedInFathers : C → Prop)
    (descent : C)
    (doctrine : article descent)
    (silenceOfText : ¬ repeatedInFathers descent) :
    ¬ (∀ c, article c → repeatedInFathers c) := fun h => silenceOfText (h descent doctrine)

/-- II-II.1.9, arg. 5. Reading in the Church as ultimate religious trust conflicts with directing such trust to God alone. -/
theorem the_church_cannot_be_the_ultimate_end_of_faith_as_a_creature
    {P : Type}
    (ultimateTerm : P → Prop)
    (church god : P)
    (created : church ≠ god)
    (finality : ∀ x, ultimateTerm x → x = god) :
    ¬ ultimateTerm church := fun h => created (finality church h)

/-- II-II.1.9, arg. 6. The inference to singing every symbol at Mass needs the premise that liturgical singing is the necessary means of public proposal. -/
theorem public_proposal_and_liturgical_singing_would_coincide_under_a_stronger_rule
    {C : Type}
    (creed publiclyProposed sungAtMass : C → Prop)
    (c : C)
    (faith : creed c)
    (distribution : ∀ x, creed x → publiclyProposed x)
    (bridge : ∀ x, publiclyProposed x → sungAtMass x) :
    sungAtMass c := bridge c (distribution c faith)

/-- II-II.1.9, s. c.. The authority argument appeals to Christ’s promise of the Spirit of truth to the universal Church. -/
theorem the_spirits_guidance_grounds_the_counterargument_about_the_creed
    {C : Type}
    (universallyIssued governedByTruth trustworthy : C → Prop)
    (creed : C)
    (publication : universallyIssued creed)
    (promise : ∀ x, universallyIssued x → governedByTruth x)
    (reliability : ∀ x, governedByTruth x → trustworthy x) :
    trustworthy creed := reliability creed (promise creed publication)

/-- II-II.1.9, ad 1. A collection can make dispersed teachings available without adding a claim outside the scriptural rule. -/
theorem collection_for_busy_hearers_can_preserve_scriptural_content
    {C : Type}
    (inCreed scriptural readilyOffered : C → Prop)
    (p : C)
    (included : inCreed p)
    (collection : ∀ c, inCreed c → scriptural c)
    (access : ∀ c, inCreed c → readilyOffered c) :
    readilyOffered p ∧ ¬ (∃ c, inCreed c ∧ ¬ scriptural c) := ⟨access p included, fun ⟨c, h, outside⟩ => outside (collection c h)⟩

/-- II-II.1.9, ad 2. One symbol may make an implicit teaching explicit in answer to error while preserving its received truth. -/
theorem explicitness_can_differ_without_different_faith
    {C : Type}
    (implicitInFirst explicitInFirst explicitInSecond : C → Prop)
    (p : C)
    (deposit : implicitInFirst p)
    (earlier : ¬ explicitInFirst p)
    (later : explicitInSecond p) :
    implicitInFirst p ∧ ¬ (∀ c, explicitInSecond c → explicitInFirst c) := ⟨deposit, fun h => earlier (h p later)⟩

/-- II-II.1.9, ad 3. A public profession can express the Church’s formed faith even when a particular speaker has yet to attain its form. -/
theorem the_public_profession_speaks_in_the_voice_of_the_church
    {A : Type}
    (speaksForChurch expressesFormedFaith personallyFormed : A → Prop)
    (speaker : A)
    (office : speaksForChurch speaker)
    (commonVoice : ∀ x, speaksForChurch x → expressesFormedFaith x)
    (individual : ¬ personallyFormed speaker) :
    expressesFormedFaith speaker ∧ ¬ personallyFormed speaker := ⟨commonVoice speaker office, individual⟩

/-- II-II.1.9, ad 4. An article settled earlier can remain part of the shared profession without repetition where no fresh dispute calls for it. -/
theorem a_later_symbol_can_presuppose_an_earlier_article
    {C : Type}
    (earlierSettled retained repeated : C → Prop)
    (descent : C)
    (apostles : earlierSettled descent)
    (continuity : ∀ c, earlierSettled c → retained c)
    (laterText : ¬ repeated descent) :
    retained descent ∧ ¬ repeated descent := ⟨continuity descent apostles, laterText⟩

/-- II-II.1.9, ad 5. Where the preposition is read, Aquinas directs the religious act toward the Spirit sanctifying the Church. -/
theorem a_reference_to_the_church_can_terminate_in_the_sanctifying_spirit
    {P : Type}
    (sanctifies : P → P → Prop)
    (termOfTrust : P → Prop)
    (spirit church : P)
    (sanctification : sanctifies spirit church)
    (reading : ∀ x, sanctifies x church → termOfTrust x) :
    sanctifies spirit church ∧ termOfTrust spirit := ⟨sanctification, reading spirit sanctification⟩

/-- II-II.1.9, ad 6. Aquinas connects the public liturgical use of the later explanatory creed to its conditions of composition and use. -/
theorem different_settings_account_for_different_public_uses
    {C : Type}
    (explanatory publicPeace sungPublicly : C → Prop)
    (fathers : C)
    (laterCreed : explanatory fathers)
    (circumstances : publicPeace fathers)
    (liturgy : ∀ c, explanatory c → publicPeace c → sungPublicly c) :
    sungPublicly fathers := liturgy fathers laterCreed circumstances

/-- II-II.1.10, arg. 1. The objection infers an end of further explanation if increasing proximity to Christ were its only possible cause. -/
theorem cessation_of_an_earlier_cause_does_not_alone_exclude_later_exposition
    {T : Type}
    (priorCause furtherExposition : T → Prop)
    (now : T)
    (cessation : ¬ priorCause now)
    (exclusive : ∀ t, furtherExposition t → priorCause t) :
    ¬ furtherExposition now := fun h => cessation (exclusive now h)

/-- II-II.1.10, arg. 2. The conciliar prohibition would bar an edition if the proposed act fell under precisely the prohibition. -/
theorem a_universal_prohibition_would_exclude_private_power_to_publish
    {A : Type}
    (prohibited permitted : A → Prop)
    (newEdition : A)
    (scopeOfBan : prohibited newEdition)
    (authority : ∀ a, prohibited a → ¬ permitted a) :
    ¬ permitted newEdition := authority newEdition scopeOfBan

/-- II-II.1.10, arg. 3. The objection treats authorship of a doctrinal text as sufficient for authoritative promulgation. -/
theorem athanasiuss_text_challenges_exclusive_authority_if_compilation_equals_definition
    {A : Type}
    (composed promulgates pontiff : A → Prop)
    (athanasius : A)
    (textual : composed athanasius)
    (office : ¬ pontiff athanasius)
    (identification : ∀ a, composed a → promulgates a) :
    ¬ (∀ a, promulgates a → pontiff a) := fun h => office (h athanasius (identification athanasius textual))

/-- II-II.1.10, s. c.. The counterargument uses its canonical premise about the authority summoning the general council which issues a symbol. -/
theorem an_authorized_general_council_connects_the_creed_to_papal_authority
    {C P : Type}
    (issues : C → Prop)
    (summonedBy : C → P → Prop)
    (authorizes : P → C → Prop)
    (council : C)
    (pontiff : P)
    (act : issues council)
    (jurisdiction : summonedBy council pontiff)
    (councilRule : ∀ c p, issues c → summonedBy c p → authorizes p c) :
    authorizes pontiff council := councilRule council pontiff act jurisdiction

/-- II-II.1.10, ad 1. A new distortion of an already sufficient teaching can create a new pedagogical need for exposition. -/
theorem apostolic_sufficiency_can_coexist_with_later_need_for_clarification
    {C : Type}
    (sufficientDeposit distorted needsClarification : C → Prop)
    (doctrine : C)
    (sufficiency : sufficientDeposit doctrine)
    (abuse : distorted doctrine)
    (remedy : ∀ c, distorted c → needsClarification c) :
    sufficientDeposit doctrine ∧ needsClarification doctrine := ⟨sufficiency, remedy doctrine abuse⟩

/-- II-II.1.10, ad 2. Expounding an unchanged faith by conciliar authority falls outside a prohibition on putting forward a different faith under a private claim. -/
theorem a_prohibition_of_another_faith_differs_from_explaining_the_same_faith
    {A : Type}
    (maintainsFaith substitutesFaith prohibitedAsDifferentFaith : A → Prop)
    (exposition : A)
    (continuity : maintainsFaith exposition)
    (exclusion : ∀ a, maintainsFaith a → ¬ substitutesFaith a)
    (scopeOfBan : ∀ a, prohibitedAsDifferentFaith a → substitutesFaith a) :
    ¬ prohibitedAsDifferentFaith exposition := fun h => exclusion exposition continuity (scopeOfBan exposition h)

/-- II-II.1.10, ad 3. Aquinas distinguishes the attributed composition of Athanasius from the official reception by which the text came to serve as a rule. -/
theorem teaching_and_its_authoritative_reception_are_distinct_acts
    {A C : Type}
    (composed receives : A → C → Prop)
    (acceptedRule : C → Prop)
    (author pontiff : A)
    (textOfFaith : C)
    (teacher : composed author textOfFaith)
    (reception : receives pontiff textOfFaith)
    (authority : ∀ c, receives pontiff c → acceptedRule c) :
    composed author textOfFaith ∧ acceptedRule textOfFaith := ⟨teacher, authority textOfFaith reception⟩

end Aquinas.FaithCreedsDisputed
