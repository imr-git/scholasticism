import Scholasticism.Lombard.OathObligationAndGraceArguments
import Scholasticism.Aquinas.MosesDavidSamuelAndTheStagesOfRevelationDisputed
import Scholasticism.Aquinas.PublicObligationTheConscienceOfTheRulerAndEquitableJudgment
import Scholasticism.Aquinas.ThePromiseToAbrahamTheScopeOfTheLawAndItsTime

namespace Aquinas.TheGoodOfThePreceptItsMinistersAndThePeopleOfThePromise

/-- I-II.98.1, ad 1. Aquinas reads Ezekiel’s language of defilement manifestatively. A worshipper may already bear the fault at the time of an offering that discloses it. Distinguishing the original fault from its manifestation leaves the rite’s inability to cleanse compatible with the service of disclosure. -/
theorem a_rite_showing_an_existing_fault_need_not_cause_that_fault_or_itself_confer_the_cleanliness_that_it_signifies
    {P : Type}
    (worshipper : P)
    (alreadyAtFault offering reveals firstCausedByRite cleansed : P → Prop)
    (prior : alreadyAtFault worshipper)
    (sign : offering worshipper)
    (disclosure : ∀ p, alreadyAtFault p → offering p → reveals p)
    (temporal : ∀ p, alreadyAtFault p → ¬ firstCausedByRite p)
    (lack : ¬ cleansed worshipper) :
    (reveals worshipper ∧ ¬ firstCausedByRite worshipper ∧ ¬ cleansed worshipper) ∧ ¬ (∀ p, reveals p → cleansed p) := by
  have h := disclosure _ prior sign
  exact ⟨⟨h,temporal _ prior,lack⟩,fun all => lack (all _ h)⟩

/-- I-II.98.1, ad 2. Lombard’s III.40 c.2 draws the good moral command from Romans 7 into the discussion of the killing letter. Aquinas further identifies sin as the efficient cause and the command as an occasion the subject takes. Combining these inferences excludes both the ceremonial restriction and the inference that the prohibition is itself the cause of the fault. -/
theorem pauls_prohibition_of_coveting_gives_an_instance_of_a_good_moral_command_taken_as_an_occasion_of_transgression_without_the_command_being_the_efficient_cause
    {P C : Type}
    (hearer : P)
    (coveting : C)
    (bound fulfills violates : P → C → Prop)
    (grace : P → Prop)
    (good moral ceremonial occasion efficient : C → Prop)
    (precept : good coveting)
    (obligation : bound hearer coveting)
    (unaided : ¬ grace hearer)
    (required : ∀ p, fulfills p coveting → grace p)
    (failure : ∀ p, bound p coveting → ¬ fulfills p coveting → violates p coveting)
    (matter : moral coveting)
    (distinction : ∀ c, moral c → ¬ ceremonial c)
    (misuse : ∀ c, violates hearer c → occasion c)
    (responsibility : ¬ efficient coveting) :
    (good coveting ∧ moral coveting ∧ occasion coveting ∧ ¬ efficient coveting) ∧ ¬ (∀ c, good c → violates hearer c → ceremonial c) ∧ ¬ (∀ c, occasion c → efficient c) := by
  have h := Lombard.the_law_against_coveting_is_a_moral_instance_of_the_killing_letter_even_without_a_ceremonial_command hearer coveting bound fulfills violates grace good moral ceremonial precept obligation unaided required failure matter distinction
  have o := misuse _ h.1.2.2
  exact ⟨⟨h.1.1,h.1.2.1,o,responsibility⟩,h.2.1,fun all => responsibility (all _ o)⟩

/-- I-II.98.1, co.. Aquinas locates the distinction of perfect and imperfect goodness in relation to an end. Of two remedies which assist recovery, one may suffice to heal and the other lack that power. The latter is still good in the respect in which it assists. -/
theorem a_remedy_that_helps_the_sick_person_toward_recovery_can_be_good_in_its_contribution_before_it_is_sufficient_to_cure
    {R : Type}
    (supportive curative : R)
    (helps sufficient good : R → Prop)
    (effects : helps supportive ∧ helps curative)
    (powers : ¬ sufficient supportive ∧ sufficient curative)
    (contribution : ∀ r, helps r → good r) :
    (good supportive ∧ ¬ sufficient supportive ∧ good curative ∧ sufficient curative) ∧ ¬ (∀ r, good r → sufficient r) := by
  have h := contribution _ effects.1
  exact ⟨⟨h,powers.1,contribution _ effects.2,powers.2⟩,fun all => powers.1 (all _ h)⟩

/-- I-II.98.1, ad 3. Acts 15 follows the reference to the unbearable yoke with Peter’s statement that both groups are saved by the Lord’s grace. Difference over the imposition of a yoke and agreement about the means of salvation can be jointly affirmed. -/
theorem peters_shared_reliance_on_grace_in_acts_does_not_require_putting_the_same_legal_yoke_on_the_gentile_disciples
    {G : Type}
    (hearers gentiles : G)
    (receivesGrace saved bearsYoke : G → Prop)
    (gifts : receivesGrace hearers ∧ receivesGrace gentiles)
    (reliance : ∀ g, receivesGrace g → saved g)
    (decision : ¬ bearsYoke gentiles) :
    (saved hearers ∧ saved gentiles ∧ ¬ bearsYoke gentiles) ∧ ¬ (∀ g, saved g → bearsYoke g) := by
  have g := reliance _ gifts.2
  exact ⟨⟨reliance _ gifts.1,g,decision⟩,fun all => decision (all _ g)⟩

/-- I-II.98.2, s. c.. The earlier judgment on Matthew 15 supplies the actual conflict with honoring a parent, and the present counterauthority adds Jesus’s explicit attribution of that precept. This pair of conclusions identifies an example of divine authorship and a conflicting human tradition; it is not yet a proof of the authorship of every Mosaic statute. -/
theorem the_tradition_excusing_the_withholding_of_parental_support_cannot_displace_the_precept_jesus_identifies_as_divine_in_the_mosaic_law
    {P R : Type}
    (speaker : P)
    (precept : R)
    (invokesGift supportsParent honorsParent followsTradition : P → Prop)
    (inMosaic calledDivine fromGod : R → Prop)
    (caseOfGift : invokesGift speaker ∧ followsTradition speaker)
    (tradition : ∀ p, invokesGift p → followsTradition p → ¬ supportsParent p)
    (honor : ∀ p, honorsParent p → supportsParent p)
    (written : inMosaic precept)
    (attribution : calledDivine precept)
    (testimony : ∀ r, calledDivine r → fromGod r) :
    (followsTradition speaker ∧ ¬ honorsParent speaker) ∧ (∃ r, inMosaic r ∧ fromGod r) ∧ ¬ (∀ r, inMosaic r → ¬ fromGod r) := by
  have h := Aquinas.PublicObligationTheConscienceOfTheRulerAndEquitableJudgment.the_tradition_in_matthew_cannot_release_the_speaker_from_honoring_a_parent_if_its_proclaimed_gift_blocks_the_support_owed speaker invokesGift supportsParent honorsParent followsTradition caseOfGift tradition honor
  have d := Aquinas.TheGoodnessOfTheMosaicLawAndTheOfficeOfItsMessengers.christs_identification_of_honoring_ones_parents_as_gods_command_supplies_an_instance_of_divine_legislation_in_the_mosaic_text precept inMosaic calledDivine fromGod written attribution testimony
  exact ⟨h.1,d⟩

/-- I-II.98.2, co.. Luke 24 and John 5 supply the witness of writings. Aquinas also assigns to a community’s exclusion of idolatry a preparatory function in worship. One instrument can serve both functions even though a practice ordering worship need not itself contain a predictive statement. -/
theorem testimony_about_the_coming_christ_and_instruction_in_the_worship_of_one_god_are_distinct_ways_a_law_can_prepare_its_hearers
    {I : Type}
    (law practice : I)
    (bearsWitness formsWorship prepares : I → Prop)
    (both : bearsWitness law ∧ formsWorship law)
    (independent : formsWorship practice ∧ ¬ bearsWitness practice)
    (preparation : ∀ i, bearsWitness i ∨ formsWorship i → prepares i) :
    (bearsWitness law ∧ formsWorship law ∧ prepares law) ∧ (prepares practice ∧ ¬ bearsWitness practice) ∧ ¬ (∀ i, prepares i → bearsWitness i) := by
  have p := preparation _ (Or.inr independent.1)
  exact ⟨⟨both.1,both.2,preparation _ (Or.inl both.1)⟩,⟨p,independent.2⟩,fun all => independent.2 (all _ p)⟩

/-- I-II.98.2, ad 2. Hebrews 7 contrasts a former command concerning priesthood with the introduction of a better hope. Galatians compares the law to a tutor. Teaching at the proper time and cessation of that office at a later stage are compatible with a good earlier preparation. -/
theorem the_better_hope_in_hebrews_can_replace_an_earlier_priestly_order_without_making_its_preparatory_work_bad_at_the_earlier_time
    {T : Type}
    (early late : T)
    (appointed prepares stillNeeded : T → Prop)
    (initial : appointed early ∧ prepares early)
    (stage : stillNeeded early ∧ ¬ stillNeeded late)
    (regular : ∀ t, appointed t → stillNeeded t) :
    (appointed early ∧ prepares early ∧ ¬ appointed late) ∧ ¬ (∀ t u, appointed t → appointed u) := by
  have n := fun h => stage.2 (regular _ h)
  exact ⟨⟨initial.1,initial.2,n⟩,fun all => n (all _ _ initial.1)⟩

/-- I-II.98.3, co.. The builder assembles the ship and the assistants prepare material. Aquinas cites this difference to make intelligible a distinction between the principal final act and subordinate preparations. The analogy depends upon a common work and allows different agents to perform distinct operations. -/
theorem the_shipbuilders_assembly_and_the_helpers_preparation_can_be_distinct_acts_ordered_to_a_single_finished_ship
    {A W : Type}
    (builder assistant : A)
    (preparation assembly : W)
    (performs : A → W → Prop)
    (contributes : W → Prop)
    (labor : performs builder assembly ∧ performs assistant preparation)
    (division : ¬ performs assistant assembly)
    (commonEnd : contributes assembly ∧ contributes preparation) :
    (contributes preparation ∧ contributes assembly ∧ builder ≠ assistant) ∧ preparation ≠ assembly ∧ ¬ (∀ a w, performs a w → contributes w → performs a assembly) := by
  exact ⟨⟨commonEnd.2,commonEnd.1,fun eq => division (eq ▸ labor.1)⟩,fun eq => division (eq ▸ labor.2),fun all => division (all _ _ labor.2 commonEnd.2)⟩

/-- I-II.98.3, ad 2. Augustine reads the request in Exodus as desire for what was still unseen; he then allows that the requested vision was granted when Moses was withdrawn from ordinary sensation, appealing to Numbers 12. Cajetan directs the reader to II–II.174. The earlier proof excludes permanent enjoyment even where one episode of vision is granted. -/
theorem mosess_request_to_see_the_glory_at_one_encounter_is_consistent_with_an_exceptional_vision_on_another_occasion
    {T : Type}
    (sees desires : T → Prop)
    (permanent : Prop)
    (exceptional conversation : T)
    (vision : sees exceptional)
    (request : desires conversation ∧ ¬ sees conversation)
    (permanence : permanent → ∀ t, sees t) :
    (desires conversation ∧ ¬ sees conversation ∧ (∃ t, sees t)) ∧ ¬ permanent ∧ conversation ≠ exceptional := by
  have h := Aquinas.MosesDavidSamuelAndTheStagesOfRevelationDisputed.an_episode_of_vision_in_moses_does_not_establish_his_permanent_enjoyment_of_it sees permanent exceptional conversation vision request.2 permanence
  exact ⟨⟨request.1,request.2,h.1⟩,h.2,fun eq => request.2 (eq ▸ vision)⟩

/-- I-II.98.4, arg. 1. The running Latin, the fortes variant and the Greek phrase for dispersed Israel vary the description of the restoration. All retain light reaching the nations. A shared universal scope of the promised good by itself does not require each nation to have received the same preparatory observances. -/
theorem three_wordings_for_the_restoration_of_israel_in_isaiah_preserve_the_promise_of_light_to_the_nations_without_stating_identical_legal_observances
    {W P : Type}
    (latin variant greek : W)
    (israel other : P)
    (promisesLight : W → P → Prop)
    (receivesObservance : P → Prop)
    (universal : ∀ w p, promisesLight w p)
    (scope : receivesObservance israel ∧ ¬ receivesObservance other) :
    (promisesLight latin other ∧ promisesLight variant other ∧ promisesLight greek other) ∧ ¬ (∀ w p, promisesLight w p → receivesObservance p) ∧ israel ≠ other := by
  exact ⟨⟨universal _ _,universal _ _,universal _ _⟩,fun all => scope.2 (all latin other (universal _ _)),fun eq => scope.2 (eq ▸ scope.1)⟩

/-- I-II.98.4, co.. Deuteronomy 9:4–6 supplies both a rejected explanation of possession and the promise sworn to the fathers. The golden calf supplies a counterexample to the proposed uninterrupted fidelity. Fulfilment, gift and the possibility of serious later breach are therefore compatible. -/
theorem fulfillment_of_an_earlier_promise_and_the_gift_of_land_can_agree_with_the_explicit_denial_that_the_recipients_righteousness_earned_that_gift
    {P : Type}
    (israel : P)
    (sworn granted earned faithful : P → Prop)
    (oath : sworn israel)
    (fulfilment : ∀ p, sworn p → granted p)
    (denial : ¬ earned israel)
    (calf : ¬ faithful israel) :
    (granted israel ∧ ¬ earned israel ∧ ¬ faithful israel) ∧ ¬ (∀ p, granted p → earned p ∨ faithful p) := by
  have h := fulfilment _ oath
  exact ⟨⟨h,denial,calf⟩,fun all => (all _ h).elim denial calf⟩

/-- I-II.98.4, ad 2. Augustine’s cited argument about divine teaching includes the example of a city with just one literacy teacher. Every resident who learns letters learns from that teacher. A resident who does not learn refutes the distinct assertion that every resident becomes a pupil. -/
theorem augustines_only_teacher_of_letters_can_teach_every_actual_pupil_in_a_city_without_teaching_every_resident_of_that_city
    {P : Type}
    (pupil nonlearner : P)
    (learns taughtHere resident : P → Prop)
    (city : resident pupil ∧ resident nonlearner)
    (contrast : learns pupil ∧ ¬ learns nonlearner)
    (teacher : ∀ p, resident p → (taughtHere p ↔ learns p)) :
    (taughtHere pupil ∧ ¬ taughtHere nonlearner) ∧ (∀ p, resident p → learns p → taughtHere p) ∧ ¬ (∀ p, resident p → taughtHere p) := by
  have n := fun h => contrast.2 ((teacher _ city.2).1 h)
  exact ⟨⟨(teacher _ city.1).2 contrast.1,n⟩,fun p r => (teacher p r).2,fun all => n (all _ city.2)⟩

/-- I-II.98.5, arg. 3. Exodus 12:48–49 follows the condition for a resident outsider with one law for resident and native. The same obligations inside the community are compatible with the admission requirements being unsatisfied by a third person. Equal treatment within its proper domain does not abolish the domain. -/
theorem the_rule_for_native_and_admitted_resident_at_passover_gives_equal_conditions_after_admission_without_making_admission_unconditional
    {P : Type}
    (native admitted outsider : P)
    (inside eligible celebrates : P → Prop)
    (standing : inside native ∧ inside admitted ∧ ¬ inside outsider)
    (equalRule : ∀ p, inside p → (celebrates p ↔ eligible p))
    (eligiblePair : eligible native ∧ eligible admitted)
    (border : ∀ p, celebrates p → inside p) :
    (celebrates native ∧ celebrates admitted ∧ ¬ celebrates outsider) ∧ ¬ (∀ p, celebrates p) := by
  have n := fun h => standing.2.2 (border _ h)
  exact ⟨⟨(equalRule _ standing.1).2 eligiblePair.1,(equalRule _ standing.2.1).2 eligiblePair.2,n⟩,fun all => n (all _)⟩

/-- I-II.98.5, s. c.. Dionysius names Melchizedek a priest of the true God as well as a worshipper and infers that he led others. His separate examples of Pharaoh and the Babylonian ruler distinguish holy interpreters of the angelic visions from their royal recipients. The priest furnishes a case outside Israel in this exposition. -/
theorem melchizedeks_priesthood_and_his_leading_others_to_god_distinguish_personal_conversion_from_angelic_guidance_exclusive_to_israel
    {P : Type}
    (priest : P)
    (worships servesAsPriest guides belongsToIsrael : P → Prop)
    (worship : worships priest)
    (title : servesAsPriest priest)
    (hierarchy : ∀ p, servesAsPriest p → guides p)
    (external : ¬ belongsToIsrael priest) :
    (worships priest ∧ guides priest ∧ ¬ belongsToIsrael priest) ∧ ¬ (∀ p, guides p → belongsToIsrael p) := by
  have h := hierarchy _ title
  exact ⟨⟨worship,h,external⟩,fun all => external (all _ h)⟩

/-- I-II.98.5, co.. The source in Deuteronomy 26:1–3 places the confession at entry into and possession of the sworn land, on presenting first fruits. The apparatus supplies the content the brief printed citation leaves implicit. Natural obligation in a person outside that ritual situation does not entail the specific profession. -/
theorem the_first_fruits_profession_confesses_entry_into_a_promised_land_and_need_not_be_required_of_every_person_bound_by_natural_law
    {P : Type}
    (offerer other : P)
    (natural owesProfession entersLand presentsFirstFruits : P → Prop)
    (common : natural offerer ∧ natural other)
    (context : entersLand offerer ∧ presentsFirstFruits offerer)
    (outside : ¬ entersLand other)
    (scope : ∀ p, owesProfession p ↔ entersLand p ∧ presentsFirstFruits p) :
    (owesProfession offerer ∧ natural other ∧ ¬ owesProfession other) ∧ ¬ (∀ p, natural p → owesProfession p) := by
  have n := fun h => outside ((scope _).1 h).1
  exact ⟨⟨(scope _).2 context,common.2,n⟩,fun all => n (all _ common.2)⟩

/-- I-II.98.6, s. c.. Galatians 3:17 gives a stated interval of 430 years and refuses to treat the later law as annulling the promise. The ordering in the gloss places the earlier experience before the written law and the seed after it. The chronological inequality is a separate consequence from the continuing force of the promise. -/
theorem the_later_giving_of_the_law_does_not_cancel_the_earlier_promise_it_is_ordered_to_serve_in_galatians
    {T : Type}
    (experience law seed : T)
    (precedes : T → T → Prop)
    (promiseYear lawYear : Nat)
    (confirmed abrogated : Prop)
    (orderOfNeed : precedes experience law)
    (promise : precedes law seed)
    (transit : ∀ x y z, precedes x y → precedes y z → precedes x z)
    (order : ∀ x, ¬ precedes x x)
    (interval : lawYear = promiseYear + 430)
    (assurance : confirmed)
    (integrity : confirmed → ¬ abrogated) :
    (precedes experience seed ∧ law ≠ seed) ∧ (promiseYear < lawYear ∧ ¬ abrogated) := by
  have h := Aquinas.ThePromiseToAbrahamTheScopeOfTheLawAndItsTime.the_gloss_on_galatians_places_the_written_law_after_the_experience_of_natural_weakness_and_before_the_promised_seed experience law seed precedes orderOfNeed promise transit order
  exact ⟨h.1,by omega,integrity assurance⟩

/-- I-II.98.6, co.. Cajetan distinguishes the temporal interval established in the answer from the precise moment settled in the replies. Two possible dates are both strictly between the endpoints. The emergence of a free people capable of receiving common legislation is a further condition by which Aquinas determines the Mosaic time. -/
theorem establishing_that_a_written_law_should_come_between_nature_and_grace_leaves_the_exact_time_of_moses_to_an_additional_premise
    {T : Type}
    (one another : T)
    (between freePeople : T → Prop)
    (middle : between one ∧ between another)
    (community : freePeople one ∧ ¬ freePeople another) :
    ((between one ∧ freePeople one) ∧ between another ∧ ¬ freePeople another) ∧ one ≠ another ∧ ¬ (∀ t, between t → freePeople t) := by
  exact ⟨⟨⟨middle.1,community.1⟩,middle.2,community.2⟩,fun eq => community.2 (eq ▸ community.1),fun all => community.2 (all _ middle.2)⟩

/-- I-II.98.6, ad 3. Romans 4:10–12 places Abraham’s faith before the sign of circumcision. Aquinas adds that the whole people bearing the sign received the law, including those outside the particular ancestral line through David. The class marked by the sign cannot be recovered merely from membership of that line. -/
theorem a_covenantal_sign_of_prior_faith_can_mark_a_people_more_widely_than_the_familial_line_in_which_christ_is_to_be_born
    {P : Type}
    (ancestor kinsman : P)
    (marked inLine receivesLaw : P → Prop)
    (members : marked ancestor ∧ marked kinsman)
    (family : inLine ancestor ∧ ¬ inLine kinsman)
    (community : ∀ p, marked p → receivesLaw p) :
    (receivesLaw ancestor ∧ receivesLaw kinsman ∧ ¬ inLine kinsman) ∧ ¬ (∀ p, receivesLaw p → inLine p) := by
  have k := community _ members.2
  exact ⟨⟨community _ members.1,k,family.2⟩,fun all => family.2 (all _ k)⟩

/-- I-II.98.1, ad 2. Aquinas gives two reasons for greater transgression after prohibition: the added gravity of breaking an express command and heightened desire for the forbidden. Holding desire fixed in a comparison with an earlier wrong isolates the first reason. The claim that people sometimes desire the forbidden more is not needed for that part of the inference. -/
theorem a_prohibition_can_add_a_ground_of_guilt_even_when_the_strength_of_the_desire_remains_the_same_on_the_two_occasions
    (priorGravity increase desireEarly desireLate : Nat)
    (addition : 0 < increase)
    (fixedDesire : desireEarly = desireLate) :
    (priorGravity < priorGravity + increase ∧ desireEarly = desireLate) ∧ ¬ (priorGravity < priorGravity + increase → desireEarly < desireLate) := by omega

/-- I-II.98.4, ad 3. The reply groups bodily assistance and angelic offices with goods due in the order of nature rather than with a specific people’s additional privileges. Psalm 35:7 gives the concrete instance of a divine preservation common to human and animal. The reading concerns bodily aid in this argument. -/
theorem the_psalms_joint_reference_to_humans_and_animals_supplies_a_common_bodily_benefit_without_assigning_both_the_special_observances_of_the_law
    {B : Type}
    (human animal : B)
    (bodilyAid chargedWithRites : B → Prop)
    (psalm : bodilyAid human ∧ bodilyAid animal)
    (distinction : chargedWithRites human ∧ ¬ chargedWithRites animal) :
    (bodilyAid human ∧ bodilyAid animal ∧ ¬ chargedWithRites animal) ∧ ¬ (∀ b, bodilyAid b → chargedWithRites b) ∧ human ≠ animal := by
  exact ⟨⟨psalm.1,psalm.2,distinction.2⟩,fun all => distinction.2 (all _ psalm.2),fun eq => distinction.2 (eq ▸ distinction.1)⟩

/-- I-II.98.6, arg. 3. The Vulgate wording concerning the anointed of the God of Jacob is read by the objector as a renewed promise. A reading describing David as the anointed directly names the status of the speaker. Even when the dynastic promise is granted independently, neither statement implies that the law was given only to the members of David’s branch. -/
theorem davids_own_anointing_and_the_promise_of_an_anointed_descendant_are_distinct_referents_in_the_witnesses_to_the_last_words_of_david
    {P : Type}
    (david descendant other : P)
    (anointed promised receivesLaw inDavidicLine : P → Prop)
    (speaker : anointed david)
    (promise : promised descendant ∧ inDavidicLine descendant)
    (wider : receivesLaw other ∧ ¬ inDavidicLine other) :
    (anointed david ∧ promised descendant ∧ receivesLaw other) ∧ ¬ (∀ p, receivesLaw p → inDavidicLine p) ∧ descendant ≠ other := by
  exact ⟨⟨speaker,promise.1,wider.1⟩,fun all => wider.2 (all _ wider.1),fun eq => wider.2 (eq ▸ promise.2)⟩

end Aquinas.TheGoodOfThePreceptItsMinistersAndThePeopleOfThePromise
