import Scholasticism.Aquinas.TheCitizensEducationAndTheActsOfTheLawgiver
import Scholasticism.Aquinas.TheEternalMeasureTheWrittenHeartAndTheTwoCovenants
import Scholasticism.Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed
import Scholasticism.Aquinas.SocratesSittingAndTheTwoWaysAJudgmentChanges
import Scholasticism.Aquinas.CreatedNecessityNaturalAgencyAndWillingObedience

namespace Aquinas.KnowingAndJudgingTheMeasureOfCreatedActs

/-- I-II.93.1, arg. 3. True Religion 30.56 gives a forum and a gem of different size, each judged by the whole rule of squareness. Their different magnitudes therefore do not measure the rule. The distinction of mutable human judgment and an unchanging standard in the Prima identifies the further inference. -/
theorem augustines_square_forum_and_small_square_gem_can_be_judged_by_one_unchanging_rule_though_the_judging_mind_can_err
    {K O : Type}
    (mind standard : K)
    (forum gem : O)
    (varies : K → Prop)
    (size : O → Nat)
    (judgesBy : O → K → Prop)
    (fallible : varies mind)
    (fixed : ¬ varies standard)
    (differingSize : size forum ≠ size gem)
    (sameRule : judgesBy forum standard ∧ judgesBy gem standard) :
    (standard ≠ mind ∧ judgesBy forum standard ∧ judgesBy gem standard) ∧ forum ≠ gem ∧ ¬ (∀ x y k, judgesBy x k → judgesBy y k → size x = size y) := by
  have h := Aquinas.Prima.augustines_comparison_with_a_mutable_mind_excludes_equality_with_an_unchanging_standard K mind standard varies fallible fixed
  exact ⟨⟨h.1,sameRule⟩,fun eq => differingSize (congrArg size eq),fun all => differingSize (all _ _ _ sameRule.1 sameRule.2)⟩

/-- I-II.93.1, ad 3. The Leonine margin cites Aristotle’s Categories for truth from what is or is not. The sitting example at Categories 5 gives an opinion held fixed across a change in its object. The corresponding Prima proof denies later conformity on exactly these conditions. -/
theorem the_unchanged_opinion_that_a_person_is_sitting_can_become_false_when_its_object_rises
    {T K : Type}
    (earlier later : T)
    (opinion reality : T → K)
    (initial : opinion earlier = reality earlier)
    (held : opinion earlier = opinion later)
    (rise : reality earlier ≠ reality later) :
    (opinion earlier = reality earlier ∧ opinion later ≠ reality later) ∧ earlier ≠ later ∧ ¬ (∀ t, opinion t = reality t) := by
  have h := Aquinas.Prima.a_true_opinion_can_become_false_when_only_the_judgment_changes_or_only_the_object_changes T K earlier later opinion reality initial
  have falseLater := h.1 held rise
  exact ⟨⟨initial,falseLater⟩,fun eq => rise (congrArg reality eq),fun all => falseLater (all _)⟩

/-- I-II.93.2, arg. 1. First Corinthians 2:10–12 maintains both the Spirit’s deep knowledge and the gift of knowledge to recipients. An independently possessed comprehension and a knowledge of things communicated by the Spirit have different scopes. -/
theorem pauls_claim_that_the_spirit_knows_gods_depths_is_compatible_with_the_recipient_learning_what_god_has_given
    {P : Type}
    (spirit recipient : P)
    (knowsDepths receivesSpirit learnsGifts : P → Prop)
    (spiritKnows : knowsDepths spirit)
    (exclusive : ∀ p, knowsDepths p → p = spirit)
    (distinct : recipient ≠ spirit)
    (reception : receivesSpirit recipient)
    (gift : ∀ p, receivesSpirit p → learnsGifts p) :
    (knowsDepths spirit ∧ learnsGifts recipient ∧ ¬ knowsDepths recipient) ∧ ¬ (∀ p, learnsGifts p → knowsDepths p) := by
  have g := gift _ reception
  have n := fun h => distinct (exclusive recipient h)
  exact ⟨⟨spiritKnows,g,n⟩,fun all => n (all _ g)⟩

/-- I-II.93.2, co.. The running text restricts vision in itself to the blessed. The apparatus reads God alone and the blessed. Restrict both descriptions to created knowers and the added divine case drops out. Allow an uncreated knower and the two lists of named subjects can differ. -/
theorem making_gods_own_knowledge_explicit_leaves_the_same_restriction_on_which_creatures_can_see_the_law_in_itself
    {P : Type}
    (god : P)
    (creature blessed : P → Prop)
    (uncreated : ¬ creature god)
    (createdBlessed : ∀ p, blessed p → creature p) :
    (∀ p, creature p → ((p = god ∨ blessed p) ↔ blessed p)) ∧ ¬ (∀ p, (p = god ∨ blessed p) ↔ blessed p) := by
  constructor
  · intro p c
    exact ⟨fun h => h.elim (fun e => False.elim (uncreated (e ▸ c))) id,Or.inr⟩
  · intro all
    exact uncreated (createdBlessed _ ((all god).1 (Or.inl rfl)))

/-- I-II.93.2, ad 3. Augustine True Religion 31.58 compares an instituted judge using an established temporal law with a good lawmaker consulting the eternal law. The II–II discussion has already extracted the judge’s counterexample to a general right of revision. Consulting an even higher standard supplies the distinct second case. -/
theorem a_judge_can_apply_a_temporal_law_and_a_lawgiver_can_consult_the_eternal_measure_without_either_being_commissioned_to_revise_the_measure_used
    {P R : Type}
    (judge lawgiver : P)
    (temporal eternal : R)
    (applies mayRevise consults : P → R → Prop)
    (office : applies judge temporal)
    (limit : ¬ mayRevise judge temporal)
    (inquiry : consults lawgiver eternal)
    (higher : ¬ mayRevise lawgiver eternal) :
    (¬ (∀ p r, applies p r → mayRevise p r)) ∧ (consults lawgiver eternal ∧ ¬ mayRevise lawgiver eternal) ∧ ¬ (∀ p r, consults p r → mayRevise p r) := by
  have publicDuty := Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed.augustine_distinguishes_the_decision_to_institute_a_temporal_law_from_a_judges_commission_to_apply_it applies mayRevise judge temporal office limit
  exact ⟨publicDuty,⟨inquiry,higher⟩,fun all => higher (all _ _ inquiry)⟩

/-- I-II.93.3, arg. 2. Isaiah 10:1–2 continues from the writers of unjust statutes to their effects on the needy, widows and orphans. The concrete deprivation identifies why an enacted rule can fall outside justice. The same passage is used in II–II.60.5 against indiscriminate reliance on a written ruling. -/
theorem isaiahs_decree_denying_the_poor_a_hearing_and_prejudicing_widows_is_an_enactment_whose_existence_does_not_establish_its_justice
    {R : Type}
    (decree : R)
    (written deniesPoorHarmsWidows unjust obligatory : R → Prop)
    (enacted : written decree)
    (wrong : deniesPoorHarmsWidows decree)
    (standard : ∀ r, deniesPoorHarmsWidows r → unjust r)
    (duty : ∀ r, unjust r → ¬ obligatory r) :
    (written decree ∧ unjust decree ∧ ¬ obligatory decree) ∧ ¬ (∀ r, written r → obligatory r) := by
  have unjustCase := standard _ wrong
  have general := Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed.isaiahs_reference_to_unjust_decrees_challenges_an_unqualified_requirement_to_follow_all_written_rules written unjust obligatory decree ⟨enacted,unjustCase⟩ duty
  exact ⟨⟨enacted,unjustCase,duty _ unjustCase⟩,general⟩

/-- I-II.93.3, ad 1. The earlier distinction at I–II.91.6 gives a rule relating an offense to a loss of status without licensing that offense. Here the disputed extra inference is from such a penalty to a prescription to follow the disordered inclination that remains. -/
theorem deriving_the_penal_loss_from_divine_justice_does_not_derive_a_prescription_to_follow_the_resulting_disorder
    {P A : Type}
    (person : P)
    (offense loss impulse : A)
    (performed incurs : P → A → Prop)
    (consequence : A → A → Prop)
    (permitted prescribed : A → Prop)
    (fault : performed person offense ∧ ¬ permitted offense)
    (order : consequence offense loss)
    (sanction : ∀ p a b, performed p a → consequence a b → incurs p b)
    (disorder : ¬ permitted impulse)
    (norm : ∀ a, prescribed a → permitted a) :
    (incurs person loss ∧ ¬ permitted offense ∧ ¬ prescribed impulse) ∧ ¬ (∀ a, incurs person loss → prescribed a) := by
  have effect := Aquinas.TheEternalMeasureTheWrittenHeartAndTheTwoCovenants.a_rule_governing_the_loss_of_an_office_can_explain_the_resulting_condition_without_commanding_the_fault_that_brought_about_the_loss person offense loss performed incurs consequence permitted fault order sanction
  have n := fun h => disorder (norm impulse h)
  exact ⟨⟨effect.1.2.2,effect.1.2.1,n⟩,fun all => n (all _ effect.1.2.2)⟩

/-- I-II.93.3, ad 3. I–II.92.2 distinguished a minor fault left open from an object strictly indifferent. Here the lawmaker’s lack of jurisdiction can justify withholding intervention. Approval of what the higher rule rejects would be a different act. -/
theorem civil_nonintervention_in_a_minor_fault_can_be_justified_by_limited_jurisdiction_while_approval_of_that_fault_would_contradict_the_higher_rule
    {A : Type}
    (neutral slight : A)
    (indifferentByKind minorFault leftOpen beyondOffice approved permittedAbove : A → Prop)
    (kind : indifferentByKind neutral)
    (fault : minorFault slight)
    (morality : ∀ a, minorFault a → ¬ indifferentByKind a)
    (civilScope : ∀ a, indifferentByKind a ∨ minorFault a → leftOpen a)
    (jurisdiction : beyondOffice slight)
    (higher : ¬ permittedAbove slight)
    (accord : ∀ a, approved a → permittedAbove a) :
    (leftOpen slight ∧ ¬ indifferentByKind slight ∧ beyondOffice slight ∧ ¬ approved slight) ∧ ¬ (∀ a, leftOpen a → approved a) := by
  have pair := Aquinas.TheCitizensEducationAndTheActsOfTheLawgiver.a_minor_fault_left_unprohibited_by_the_civil_rule_need_not_be_morally_indifferent_in_its_object neutral slight indifferentByKind minorFault leftOpen kind fault morality civilScope
  have n := fun h => higher (accord slight h)
  exact ⟨⟨pair.2.1.1,pair.2.1.2,jurisdiction,n⟩,fun all => n (all _ pair.2.1.1)⟩

/-- I-II.93.4, arg. 2. The objection joins 1 Corinthians 15:24 and 28. Verse 27 excludes from the things subjected to the Son the very one who subjects them. The text thus contains two directed relations whose reversal is not automatic. Aquinas’s division by the human and divine natures is a further interpretive move. -/
theorem pauls_exception_for_the_one_who_subjects_everything_distinguishes_his_relation_to_the_son_from_the_subjection_predicated_of_the_son
    {P : Type}
    (father son : P)
    (underSon : P → Prop)
    (under : P → P → Prop)
    (exception : ¬ underSon father)
    (sense : ∀ p, under p son → underSon p)
    (finalSubmission : under son father) :
    (under son father ∧ ¬ under father son) ∧ son ≠ father ∧ ¬ (∀ p q, under p q → under q p) := by
  have n := fun h => exception (sense father h)
  exact ⟨⟨finalSubmission,n⟩,fun eq => n (eq ▸ finalSubmission),fun all => n (all _ _ finalSubmission)⟩

/-- I-II.93.5, s. c.. Proverbs 8:29 in the Latin quotes an imposed limit and a law for the waters. The Masoretic text also has the sea boundary. Rahlfs–Hanhart’s Greek verse instead gives the strengthening of the foundations of the earth. All can be used in a discussion of creation, while their explicit assertions differ. -/
theorem the_hebrew_and_latin_sea_boundary_supplies_an_explicit_law_for_waters_which_the_greek_verse_about_earths_foundations_does_not_state
    {W : Type}
    (latin hebrew greek : W)
    (describesCreation seaBoundary legalTerm earthFoundation : W → Prop)
    (readings : seaBoundary latin ∧ legalTerm latin ∧ seaBoundary hebrew)
    (foundation : earthFoundation greek ∧ ¬ seaBoundary greek)
    (scopeSea : ∀ w, seaBoundary w → describesCreation w)
    (scopeEarth : ∀ w, earthFoundation w → describesCreation w) :
    (describesCreation latin ∧ describesCreation hebrew ∧ describesCreation greek) ∧ (legalTerm latin ∧ ¬ seaBoundary greek) ∧ ¬ (∀ w, describesCreation w → seaBoundary w) := by
  have g := scopeEarth _ foundation.1
  exact ⟨⟨scopeSea _ readings.1,scopeSea _ readings.2.2,g⟩,⟨readings.2.1,foundation.2⟩,fun all => foundation.2 (all _ g)⟩

/-- I-II.93.6, s. c.. City of God XIX.12.3 first tests order in a living body, then the body after death and the changing relations among its parts. The dominion of the ordering Creator is consistent with loss of one prior organization. The editorial variants concern the orderer and the ordering in the quotation. -/
theorem the_loss_of_the_order_of_a_living_body_in_augustines_example_does_not_remove_the_reordered_parts_from_the_common_natural_order
    {T : Type}
    (alive later : T)
    (oneLivingBody constituentsOrdered : T → Prop)
    (first : oneLivingBody alive ∧ constituentsOrdered alive)
    (death : ¬ oneLivingBody later)
    (persists : constituentsOrdered later) :
    (constituentsOrdered alive ∧ constituentsOrdered later ∧ ¬ oneLivingBody later) ∧ alive ≠ later ∧ ¬ (∀ t, constituentsOrdered t → oneLivingBody t) := by
  exact ⟨⟨first.2,persists,death⟩,fun eq => death (eq ▸ first.1),fun all => death (all _ persists)⟩

/-- I-II.93.6, co.. Augustine’s catechesis XVIII.30 compares the agent’s self-inflicted loss with the creator’s uninjured truth, power and beatitude. His paragraph says both ordering and adorning. A variant in the Summa makes ordering the verb governing the lower parts. -/
theorem divine_ordering_of_the_consequence_of_desertion_does_not_make_the_desertion_a_good_act_or_reduce_the_divine_goodness
    {P A : Type}
    (deserter creator : P)
    (act : A)
    (deserts : P → A → Prop)
    (incursLoss : P → Prop)
    (countsAsGood orderedConsequence : A → Prop)
    (remainsUnharmed : P → Prop)
    (departure : deserts deserter act)
    (injury : ∀ p a, deserts p a → incursLoss p ∧ ¬ countsAsGood a)
    (governance : ∀ p a, deserts p a → orderedConsequence a)
    (creatorUnaffected : remainsUnharmed creator) :
    (incursLoss deserter ∧ ¬ countsAsGood act ∧ orderedConsequence act ∧ remainsUnharmed creator) ∧ ¬ (∀ a, orderedConsequence a → countsAsGood a) := by
  have h := injury _ _ departure
  have order := governance _ _ departure
  exact ⟨⟨h.1,h.2,order,creatorUnaffected⟩,fun all => h.2 (all _ order)⟩

/-- I-II.93.3, co.. Cajetan asks how revealed law can belong with secondary laws if its author is divine. He distinguishes God as author from the law received in a created subject. Acts 7:53 adds a witness who receives instruction through angelic ministry but fails to observe it. -/
theorem receiving_the_law_through_angels_and_failing_to_keep_it_distinguishes_its_reception_from_the_origin_and_success_of_obedience
    {P R : Type}
    (hearer : P)
    (rule : R)
    (receivedThroughAngels observes : P → R → Prop)
    (fromGod : R → Prop)
    (received : P → R → Prop)
    (transmission : receivedThroughAngels hearer rule)
    (reception : ∀ p r, receivedThroughAngels p r → received p r)
    (authority : fromGod rule)
    (failure : ¬ observes hearer rule) :
    (fromGod rule ∧ received hearer rule ∧ ¬ observes hearer rule) ∧ ¬ (∀ p r, fromGod r → received p r → observes p r) := by
  have has := reception _ _ transmission
  exact ⟨⟨authority,has,failure⟩,fun all => failure (all _ _ authority has)⟩

/-- I-II.93.1, arg. 1. Augustine’s question 46 excludes creation without reason and asks where the proper reasons can be. Taking each to be outside the divine mind would make God consult something external when forming creatures, a supposition Augustine rejects. Their distinction does not require that external consultation. -/
theorem the_exemplar_of_a_horse_and_that_of_a_human_can_be_distinguished_without_either_being_an_external_pattern_consulted_by_the_creator
    {P : Type}
    (humanForm horseForm : P)
    (proper internal external consultedOutside : P → Prop)
    (forms : proper humanForm ∧ proper horseForm)
    (difference : humanForm ≠ horseForm)
    (alternatives : ∀ x, proper x → internal x ∨ external x)
    (outside : ∀ x, proper x → external x → consultedOutside x)
    (independence : ∀ x, ¬ consultedOutside x) :
    (internal humanForm ∧ internal horseForm ∧ humanForm ≠ horseForm) ∧ ¬ (∀ x y, internal x → internal y → x = y) := by
  have inside : ∀ x, proper x → internal x := fun x h => (alternatives x h).elim id (fun e => False.elim (independence x (outside x h e)))
  exact ⟨⟨inside _ forms.1,inside _ forms.2,difference⟩,fun all => difference (all _ _ (inside _ forms.1) (inside _ forms.2))⟩

/-- I-II.93.2, ad 3. Job 12:11 compares the ear’s discrimination of words to the palate’s tasting of food. In his exposition on Job, Aquinas places these examples in the case for learning from experience. Testing a claim and deciding whether its underlying standard ought to be changed are different acts. -/
theorem testing_a_speech_as_the_ear_tests_words_does_not_give_the_hearer_authority_to_change_the_truth_of_its_content
    {P J : Type}
    (hearer taster : P)
    (speech food : J)
    (testsByHearing testsByTaste discriminates mayLegislate : P → J → Prop)
    (heard : testsByHearing hearer speech)
    (tasted : testsByTaste taster food)
    (auditory : ∀ p j, testsByHearing p j → discriminates p j)
    (gustatory : ∀ p j, testsByTaste p j → discriminates p j)
    (limit : ¬ mayLegislate hearer speech) :
    (discriminates hearer speech ∧ discriminates taster food) ∧ ¬ (∀ p j, discriminates p j → mayLegislate p j) := by
  have h := auditory _ _ heard
  exact ⟨⟨h,gustatory _ _ tasted⟩,fun all => limit (all _ _ h)⟩

/-- I-II.93.4, ad 4. Metaphysics V.5 distinguishes compulsion against an inclination, the necessary conclusion of a demonstration, and that which has the cause of its necessity in another. The example of a demonstration separates derived necessity from the sense involving a reluctant agent. -/
theorem a_demonstrated_conclusion_receiving_necessity_from_its_premises_is_distinct_from_a_person_externally_compelled_against_an_inclination
    {E : Type}
    (groundsOfProof result resistant : E)
    (necessary followsByProof againstInclination : E → Prop)
    (reasonsFrom : E → E → Prop)
    (grounds : necessary groundsOfProof ∧ reasonsFrom result groundsOfProof)
    (entailment : ∀ x y, reasonsFrom x y → necessary y → necessary x ∧ followsByProof x)
    (willingType : ¬ againstInclination result)
    (opposed : againstInclination resistant) :
    (necessary result ∧ followsByProof result ∧ ¬ againstInclination result) ∧ result ≠ resistant ∧ ¬ (∀ x, necessary x → againstInclination x) := by
  have h := entailment _ _ grounds.2 grounds.1
  exact ⟨⟨h.1,h.2,willingType⟩,fun eq => willingType (eq.symm ▸ opposed),fun all => willingType (all _ h.1)⟩

/-- I-II.93.5, co.. Psalm 148:3–6 summons the sun, moon and stars and grounds their existence and continuing order in the divine command. Later verses summon rulers, peoples and children. Their common summons does not say each receives a rule through rational hearing. -/
theorem a_psalm_addressing_both_heavenly_lights_and_people_can_place_them_under_one_creating_command_without_ascribing_hearing_to_both
    {S : Type}
    (light hearer : S)
    (addressed underOrder receivesByHearing : S → Prop)
    (praise : addressed light ∧ addressed hearer)
    (order : ∀ x, addressed x → underOrder x)
    (modes : ¬ receivesByHearing light ∧ receivesByHearing hearer) :
    (underOrder light ∧ underOrder hearer) ∧ light ≠ hearer ∧ ¬ (∀ x, underOrder x → receivesByHearing x) := by
  have l := order _ praise.1
  exact ⟨⟨l,order _ praise.2⟩,fun eq => modes.1 (eq.symm ▸ modes.2),fun all => modes.1 (all _ l)⟩

end Aquinas.KnowingAndJudgingTheMeasureOfCreatedActs
