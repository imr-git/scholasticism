import Scholasticism.Aquinas.SourceAndMeasureOfPriorityDisputed

namespace Aquinas.PersonalParticipationAndNearnessDisputed

/-- II-II.26.4, arg. 1. A better neighbor can be closer to God. To derive priority the objection treats this nearness as sufficient for ranking the lover’s two attachments. -/
theorem the_objector_measures_love_of_neighbor_and_self_by_their_respective_nearness_to_god
    {P : Type}
    (closerToGod shouldPrefer : P → P → Prop)
    (neighbor person : P)
    (virtue : closerToGod neighbor person)
    (measure : ∀ x y, closerToGod x y → shouldPrefer x y) :
    shouldPrefer neighbor person := measure neighbor person virtue

/-- II-II.26.4, arg. 2. The objection construes accepting a disadvantage for a friend as evidence that the agent loves that friend more than self. -/
theorem the_argument_from_proverbs_reads_acceptance_of_a_loss_as_priority_for_the_friend
    {P : Type}
    (bearsLossFor prefersOther : P → P → Prop)
    (person friend : P)
    (proverb : bearsLossFor person friend)
    (inference : ∀ x y, bearsLossFor x y → prefersOther x y) :
    prefersOther person friend := inference person friend proverb

/-- II-II.26.4, arg. 3. The objection interprets the phrase in First Corinthians 13 through a rule identifying the strongest love with seeking private advantage. -/
theorem denying_that_charity_seeks_its_own_excludes_self_preference_on_the_objectors_interpretation
    {P : Type}
    (seeksOwnAdvantage lovesSelfMost : P → Prop)
    (agent : P)
    (paul : ¬ seeksOwnAdvantage agent)
    (interpretation : ∀ p, lovesSelfMost p → seeksOwnAdvantage p) :
    ¬ lovesSelfMost agent := fun h => paul (interpretation agent h)

/-- II-II.26.4, s. c.. The texts of Leviticus 19 and Matthew 22 give the comparison. The argument adds that the exemplar has priority over what follows it. -/
theorem neighbor_love_modeled_on_self_love_receives_the_objects_order_if_the_exemplar_takes_precedence
    {L : Type}
    (modeledOn prior : L → L → Prop)
    (selfLove neighborLove : L)
    (asYourself : modeledOn neighborLove selfLove)
    (exemplarity : ∀ a b, modeledOn a b → prior b a) :
    prior selfLove neighborLove := exemplarity neighborLove selfLove asYourself

/-- II-II.26.4, ad 1. Aquinas distinguishes the standpoint of the object of charity from the standpoint of the acting person. -/
theorem the_better_neighbors_nearness_to_god_can_coexist_with_a_different_nearness_to_the_lover
    {P : Type}
    (closerToGod closerToAgent : P → P → Prop)
    (person betterNeighbor : P)
    (virtue : closerToGod betterNeighbor person)
    (personalRelation : closerToAgent person betterNeighbor)
    (direction : ∀ x y, closerToAgent x y → ¬ closerToAgent y x) :
    ¬ (∀ x y, closerToGod x y → closerToAgent x y) := fun universal => direction person betterNeighbor personalRelation (universal betterNeighbor person virtue)

/-- II-II.26.4, ad 2. Bodily loss can serve a friend and perfect the agent’s virtue. The reply then invokes the article’s earlier argument about spiritual loss through one’s own fault. -/
theorem an_aim_to_free_a_friend_does_not_make_a_choice_contrary_to_beatitude_permissible
    {A : Type}
    (rescueAim rejectsBeatitude permissible : A → Prop)
    (means : A)
    (intention : rescueAim means)
    (fault : rejectsBeatitude means)
    (charity : ∀ a, permissible a → ¬ rejectsBeatitude a) :
    rescueAim means ∧ ¬ permissible means := Aquinas.CharityAndOrder.rescuing_a_neighbor_does_not_warrant_rejecting_ones_own_final_good rescueAim rejectsBeatitude permissible means intention fault charity

/-- II-II.26.4, ad 3. Augustine’s Rule interprets Paul as preferring common goods to private ones. Aquinas again reasons from the part’s orientation to the whole. -/
theorem augustines_reading_of_what_is_ones_own_expresses_priority_for_the_common_good
    {G : Type}
    (groundedIn prior : G → G → Prop)
    (privateGood commonGood : G)
    (part : groundedIn privateGood commonGood)
    (priority : ∀ x y, groundedIn x y → prior y x)
    (direction : ∀ x y, prior x y → ¬ prior y x) :
    ¬ prior privateGood commonGood := Aquinas.CharityAndOrder.the_common_good_has_priority_even_for_a_participant_in_it groundedIn prior privateGood commonGood part priority direction

/-- II-II.26.5, arg. 1. The objector moves from the neighbor taken as a whole to that person’s body, under an assumption about distribution of priority. -/
theorem the_inference_to_preferring_a_neighbors_body_requires_priority_to_distribute_to_every_part
    {O : Type}
    (partOf prior : O → O → Prop)
    (neighbor neighborsBody myBody : O)
    (comparison : prior neighbor myBody)
    (inclusion : partOf neighborsBody neighbor)
    (distributive : ∀ x y z, prior x z → partOf y x → prior y z) :
    prior neighborsBody myBody := distributive neighbor neighborsBody myBody comparison inclusion

/-- II-II.26.5, arg. 2. The objector treats intimacy with one’s soul as the ordering principle and applies it to the body that belongs to that soul. -/
theorem the_objection_from_intimacy_with_ones_own_body_needs_constitutive_nearness_to_fix_charitys_rank
    {O : Type}
    (nearerToSoul priority : O → O → Prop)
    (body neighbor : O)
    (constitution : nearerToSoul body neighbor)
    (proposedOrder : ∀ x y, nearerToSoul x y → priority x y) :
    priority body neighbor := proposedOrder body neighbor constitution

/-- II-II.26.5, arg. 3. The objector appeals to John 15 and infers from the exceptional character of laying down one’s life to the absence of a general priority. -/
theorem the_objection_from_supererogation_needs_a_universal_duty_of_bodily_risk_as_a_test_of_priority
    {P : Type}
    (boundToRisk prioritizesNeighbor : P → Prop)
    (person : P)
    (ordinaryCase : ¬ boundToRisk person)
    (test : ∀ p, prioritizesNeighbor p → boundToRisk p) :
    ¬ prioritizesNeighbor person := fun h => ordinaryCase (test person h)

/-- II-II.26.5, s. c.. On Christian Doctrine supplies the ranking of the neighbor over one’s bodily good. -/
theorem augustines_comparison_excludes_the_reversed_priority_of_ones_body
    {O : Type}
    (prior : O → O → Prop)
    (neighbor ownBody : O)
    (augustine : prior neighbor ownBody)
    (direction : ∀ x y, prior x y → ¬ prior y x) :
    ¬ prior ownBody neighbor := direction neighbor ownBody augustine

/-- II-II.26.5, ad 1. Aquinas uses Aristotle’s account of naming something by what is principal in it and specifies the neighbor’s soul as the relevant term. -/
theorem the_principal_part_governs_the_comparison_when_neighbor_names_the_whole
    {O : Type}
    (principal : O → O)
    (prior : O → O → Prop)
    (neighbor soul myBody : O)
    (aristotelianReading : principal neighbor = soul)
    (comparison : prior (principal neighbor) myBody) :
    prior soul myBody := aristotelianReading ▸ comparison

/-- II-II.26.5, ad 2. The reply accepts the intimate relation of one’s body to one’s soul and distinguishes participation in beatitude as a second criterion. -/
theorem constitutive_nearness_and_fellowship_in_beatitude_can_order_body_and_neighbor_differently
    {O : Type}
    (constitutivelyNearer nearerInBeatitude : O → O → Prop)
    (body neighbor : O)
    (oneNature : constitutivelyNearer body neighbor)
    (sharedEnd : nearerInBeatitude neighbor body)
    (asymmetry : ∀ x y, nearerInBeatitude x y → ¬ nearerInBeatitude y x) :
    ¬ (∀ x y, constitutivelyNearer x y → nearerInBeatitude x y) := fun h => asymmetry neighbor body sharedEnd (h body neighbor oneNature)

/-- II-II.26.5, ad 3. Aquinas distinguishes the case in which care for the neighbor falls to this person from voluntarily offering extraordinary assistance. -/
theorem a_special_responsibility_can_make_a_sacrificial_act_due_without_imposing_it_in_every_case
    {P : Type}
    (responsible boundToOffer : P → Prop)
    (entrusted ordinary : P)
    (office : responsible entrusted)
    (requirement : ∀ p, responsible p → boundToOffer p)
    (ordinaryCase : ¬ boundToOffer ordinary) :
    (∃ p, boundToOffer p) ∧ ¬ (∀ p, boundToOffer p) := ⟨⟨entrusted, requirement entrusted office⟩, fun h => ordinaryCase (h ordinary)⟩

/-- II-II.26.6, arg. 1. The objection uses Augustine’s equal love together with the limit on how many people one can benefit. -/
theorem augustines_limited_opportunities_for_assistance_are_compatible_with_wishing_a_good_to_everyone
    {P : Type}
    (goodwill receivesHelp : P → Prop)
    (distant : P)
    (universalLove : ∀ p, goodwill p)
    (finiteOpportunity : ¬ receivesHelp distant) :
    ∃ p, goodwill p ∧ ¬ receivesHelp p := ⟨distant, universalLove distant, finiteOpportunity⟩

/-- II-II.26.6, arg. 2. The objection identifies God as the common reason for loving and assumes identity of reason fixes equality of degree. -/
theorem a_single_divine_reason_yields_equal_degrees_only_if_it_determines_all_differences_in_loving
    {P G R : Type}
    (reason : P → G)
    (intensity : P → R)
    (god : G)
    (a b : P)
    (first : reason a = god)
    (second : reason b = god)
    (measure : ∀ x y, reason x = reason y → intensity x = intensity y) :
    intensity a = intensity b := measure a b (first.trans second.symm)

/-- II-II.26.6, arg. 3. The objector quotes Rhetoric II on wishing another good and measures love solely by the identity of the final good wished. -/
theorem the_aristotelian_objection_equates_wishing_all_people_one_end_with_equal_love
    {P G R : Type}
    (wished : P → G)
    (degree : P → R)
    (endGood : G)
    (a b : P)
    (commonEnd : ∀ p, wished p = endGood)
    (criterion : ∀ p q, wished p = wished q → degree p = degree q) :
    degree a = degree b := criterion a b ((commonEnd a).trans (commonEnd b).symm)

/-- II-II.26.6, s. c.. Aquinas interprets the historical legal comparison in Leviticus 20 as evidence of the gravity of an offense against parents and adds a premise relating gravity to the obligation of love. -/
theorem a_comparison_of_gravity_indicates_a_difference_in_obligations_under_the_argument_from_leviticus
    {P : Type}
    (graverOffense strongerObligation : P → P → Prop)
    (parent other : P)
    (legalReading : graverOffense parent other)
    (inference : ∀ p q, graverOffense p q → strongerObligation p q) :
    strongerObligation parent other := inference parent other legalReading

/-- II-II.26.6, ad 1. In the reply to Augustine a kind of good can be willed universally even when the person cannot benefit everyone. The reply also separates intensity from inclusion. -/
theorem universal_goodwill_does_not_force_every_attachment_to_have_one_intensity
    {P G R : Type}
    (wished : P → G)
    (intensity : P → R)
    (endGood : G)
    (near far : P)
    (universality : ∀ p, wished p = endGood)
    (attachments : intensity near ≠ intensity far) :
    wished near = wished far ∧ ¬ (∀ a b, intensity a = intensity b) := ⟨(universality near).trans (universality far).symm, fun h => attachments (h near far)⟩

/-- II-II.26.6, ad 2. The reply appeals to greater goodness as a greater proximity to God while keeping the principle of comparison common. -/
theorem one_reference_to_god_can_ground_a_comparison_between_differently_related_neighbors
    {P : Type}
    (better closerToGod greaterByObject : P → P → Prop)
    (one other : P)
    (difference : better one other)
    (nearness : ∀ p q, better p q → closerToGod p q)
    (order : ∀ p q, closerToGod p q → greaterByObject p q) :
    greaterByObject one other := order one other (nearness one other difference)

/-- II-II.26.6, ad 3. The reply accepts the inference restricted to the good wished, leaving the other possible measures of love open. -/
theorem measuring_by_the_wished_good_alone_yields_equality_in_that_respect
    {P G : Type}
    (wished : P → G)
    (commonEnd : G)
    (one other : P)
    (universal : ∀ p, wished p = commonEnd) :
    wished one = wished other := (universal one).trans (universal other).symm

/-- II-II.26.7, arg. 1. The objector reads Luke’s condition about relatives as a point counting against them when compared with a good person. -/
theorem the_objections_purity_test_treats_any_ground_for_opposition_as_a_defect_in_the_whole_object
    {P : Type}
    (possibleOpposition : P → Prop)
    (higher : P → P → Prop)
    (kin goodPerson : P)
    (reading : possibleOpposition kin)
    (unqualified : ¬ possibleOpposition goodPerson)
    (criterion : ∀ p q, ¬ possibleOpposition p → possibleOpposition q → higher p q) :
    higher goodPerson kin := criterion goodPerson kin unqualified reading

/-- II-II.26.7, arg. 2. The objection appeals to conformity to God and takes such conformity to mean preservation of exactly the same order among persons. -/
theorem literal_identity_of_divine_and_human_rankings_would_transfer_the_divine_comparison
    {P : Type}
    (divinePreference humanPreference : P → P → Prop)
    (better relative : P)
    (divine : divinePreference better relative)
    (sameOrder : ∀ p q, divinePreference p q → humanPreference p q) :
    humanPreference better relative := sameOrder better relative divine

/-- II-II.26.7, arg. 3. The objector reasons from each friendship’s founding good and measures the two candidates only by how they stand to it. -/
theorem the_object_only_comparison_ranks_the_person_nearer_to_the_good_shared_in_friendship
    {P : Type}
    (closerToBeatitude higherByFoundingGood : P → P → Prop)
    (better relative : P)
    (degree : closerToBeatitude better relative)
    (foundingGood : ∀ x y, closerToBeatitude x y → higherByFoundingGood x y) :
    higherByFoundingGood better relative := foundingGood better relative degree

/-- II-II.26.7, s. c.. The opposing argument reads First Timothy 5 as imposing distinctive care for one’s household and reasons from exterior effect to interior disposition. -/
theorem special_household_care_can_indicate_a_distinct_priority_of_affection
    {P : Type}
    (specialCare specialAffection : P → Prop)
    (householder : P)
    (timothy : specialCare householder)
    (proportion : ∀ p, specialCare p → specialAffection p) :
    specialAffection householder := proportion householder timothy

/-- II-II.26.7, ad 1. Aquinas reads Luke 14 together with Micah 7. He specifies the obstruction to discipleship as what one is to oppose. -/
theorem opposing_the_obstacle_in_a_relative_does_not_entail_rejecting_the_kinship_itself
    {R : Type}
    (opposes : R → Prop)
    (obstacle kinship : R)
    (condition : opposes obstacle)
    (naturalTie : ¬ opposes kinship) :
    obstacle ≠ kinship := fun e => naturalTie (e ▸ condition)

/-- II-II.26.7, ad 2. Aquinas allows wishes fitting a human station that do not apply to God. The equality at issue concerns a corresponding relation of each lover to what belongs to them. -/
theorem proportional_conformity_can_preserve_the_relation_to_ones_own_without_copying_every_divine_wish
    {P O : Type}
    (appropriate wishes : P → O → Prop)
    (human god : P)
    (task : O)
    (belongs : appropriate human task)
    (fittingWish : ∀ p x, appropriate p x → wishes p x)
    (divineCase : ¬ wishes god task) :
    wishes human task ∧ ¬ wishes god task := ⟨fittingWish human task belongs, divineCase⟩

/-- II-II.26.7, ad 3. Aquinas refers back to the argument that the object specifies the wished good while the lover’s relation can govern the intensity of the act. -/
theorem comparisons_from_the_object_and_from_the_lover_can_run_in_different_directions
    {P : Type}
    (greaterGood greaterIntensity : P → P → Prop)
    (better relative : P)
    (objective : greaterGood better relative)
    (personal : greaterIntensity relative better)
    (direction : ∀ x y, greaterIntensity x y → ¬ greaterIntensity y x) :
    ¬ (∀ x y, greaterGood x y → greaterIntensity x y) := fun h => direction relative better personal (h better relative objective)

end Aquinas.PersonalParticipationAndNearnessDisputed
