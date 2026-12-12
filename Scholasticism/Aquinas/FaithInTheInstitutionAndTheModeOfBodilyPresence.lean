import Scholasticism.Aquinas.ObjectOfFaith
import Scholasticism.Aquinas.TheDifferenceBetweenConsecrationParticipationAndItsSign

namespace Aquinas.FaithInTheInstitutionAndTheModeOfBodilyPresence

/-- III.75.1, arg. 1. Augustine’s warning about how the disciples heard John 6 is taken to exclude actual presence. It has that consequence only if eating the body as truly present entails eating under its familiar appearance. -/
theorem a_denial_of_eating_under_the_visible_form_yields_a_denial_of_real_presence_only_if_the_visible_mode_is_required
    {G : Type}
    (gift : G)
    (eatenInOwnForm realGift : G → Prop)
    (warning : ¬ eatenInOwnForm gift)
    (interpretation : ∀ g, realGift g → eatenInOwnForm g) :
    ¬ realGift gift := fun h => warning (interpretation _ h)

/-- III.75.1, ad 1. The IV.10 account locates the visible appearance and the reality of Christ’s body in the same offering. That distinction lets Aquinas read Augustine’s negation as concerning the manner of eating. -/
theorem the_reality_of_a_body_under_a_visible_sign_does_not_require_the_body_to_present_its_own_visible_form
    {O R : Type}
    (gift : O)
    (species body : R)
    (constitutes realIn : R → O → Prop)
    (seen : R → Prop)
    (elements : constitutes species gift ∧ constitutes body gift)
    (reality : ∀ r act, constitutes r act → realIn r act)
    (sight : seen species ∧ ¬ seen body) :
    (realIn species gift ∧ realIn body gift) ∧ species ≠ body ∧ ¬ (∀ r, realIn r gift → seen r) := Lombard.the_reality_of_the_eucharistic_body_under_a_visible_species_does_not_require_its_own_form_to_appear gift species body constitutes realIn seen elements reality sight

/-- III.75.1, arg. 2. Augustine’s printed potest and the scholastic oportet differ in force. Two admissible interpretations can agree on presence at one place while differing about its exclusivity. The objection’s inference needs the restrictive reading. -/
theorem the_possibility_of_one_local_presence_is_weaker_than_the_requirement_that_visible_presence_be_restricted_to_one_place
    {W L : Type}
    (localCase extendedCase : W)
    (heaven altar : L)
    (present : W → L → Prop)
    (distinct : altar ≠ heaven)
    (localHeaven : present localCase heaven)
    (localOnly : ∀ p, present localCase p → p = heaven)
    (both : present extendedCase heaven ∧ present extendedCase altar) :
    (∃ w, present w heaven ∧ (∀ p, present w p → p = heaven)) ∧ ¬ (∀ w p, present w p → p = heaven) := ⟨⟨localCase,localHeaven,localOnly⟩,fun h => distinct (h _ _ both.2)⟩

/-- III.75.1, ad 2. Lombard IV.10 and Aquinas restrict the single-place assertion to the body in its visible human form. Aquinas appeals to Matthew 26:11 while affirming invisible sacramental presence wherever the sacrament is accomplished. -/
theorem locating_the_visible_human_form_in_heaven_does_not_make_sacramental_presence_at_an_altar_visibly_local
    {L : Type}
    (heaven altar : L)
    (visibleHuman sacramental : L → Prop)
    (distinct : altar ≠ heaven)
    (localization : ∀ p, visibleHuman p → p = heaven)
    (gift : sacramental altar) :
    ¬ visibleHuman altar ∧ ¬ (∀ p, sacramental p → visibleHuman p) := Lombard.unique_visible_human_location_is_consistent_with_presence_under_another_appearance heaven altar visibleHuman sacramental distinct localization gift

/-- III.75.1, arg. 3. The objection starts from the impossibility of a body being locally present in two places at once. A second step would be needed to make every sacramental presence a dimensional location. -/
theorem a_unique_dimensional_location_and_a_present_body_in_heaven_together_exclude_a_second_dimensional_location
    {P : Type}
    (heaven altar : P)
    (dimensional : P → Prop)
    (first : dimensional heaven)
    (uniquePlace : ∀ x y, dimensional x → dimensional y → x = y)
    (distinct : heaven ≠ altar) :
    ¬ dimensional altar := fun h => distinct (uniquePlace _ _ first h)

/-- III.75.1, ad 3. The body is circumscriptively in place through its dimensions. Aquinas denies this mode at the altars while affirming an actual sacramental presence there. The two altars therefore give a counterexample to identifying the presence relations. -/
theorem several_altars_do_not_give_a_second_dimensionally_commensurate_place_to_the_same_body
    {P : Type}
    (firstAltar secondAltar : P)
    (sacramental dimensionallyLocated : P → Prop)
    (distinct : firstAltar ≠ secondAltar)
    (gifts : sacramental firstAltar ∧ sacramental secondAltar)
    (singlePlace : ∀ x y, dimensionallyLocated x → dimensionallyLocated y → x = y) :
    ¬ (∀ p, sacramental p → dimensionallyLocated p) := fun eqv => distinct (singlePlace _ _ (eqv _ gifts.1) (eqv _ gifts.2))

/-- III.75.1, arg. 4. The objector invokes the royal official’s demand for physical attendance and the disciples’ attachment to visible Christ. To exclude sacramental bodily presence on this basis requires treating the same impediment as present in every mode. -/
theorem gregorys_rebuke_and_the_disciples_attachment_would_exclude_every_bodily_gift_only_if_it_required_visible_access
    {M : Type}
    (gift : M)
    (requiresVisibleAccess impedes rightful : M → Prop)
    (identification : requiresVisibleAccess gift)
    (impediment : ∀ m, requiresVisibleAccess m → impedes m)
    (endOfRite : ∀ m, rightful m → ¬ impedes m) :
    ¬ rightful gift := fun h => endOfRite _ h (impediment _ identification)

/-- III.75.1, ad 4. Aquinas’s appeal to Augustine on John separates the word’s spiritual character from whether its hearer benefits. A merely carnal understanding impairs that hearer’s reception of the gift. -/
theorem the_life_giving_word_can_remain_the_same_for_two_listeners_who_receive_it_differently
    {P W : Type}
    (spiritual carnal : P)
    (teaching : W)
    (lifeGiving : W → Prop)
    (understands benefits : P → W → Prop)
    (word : lifeGiving teaching)
    (first : understands spiritual teaching)
    (second : ¬ understands carnal teaching)
    (reception : ∀ p w, lifeGiving w → (benefits p w ↔ understands p w)) :
    lifeGiving teaching ∧ benefits spiritual teaching ∧ ¬ benefits carnal teaching := ⟨word,(reception _ _ word).2 first,fun h => second ((reception _ _ word).1 h)⟩

/-- III.75.1, s. c.. Hilary appeals to Christ’s declaration and to faith, and Ambrose compares the reality of the gift with the reality of the Son. The inference from declaration carries the explicit premise of the speaker’s truthfulness. -/
theorem the_appeal_to_christs_own_declaration_links_faith_in_his_divine_identity_with_his_declaration_about_the_gift
    {C : Type}
    (claim : C)
    (declares trueOf : C → Prop)
    (profession : declares claim)
    (veracity : ∀ c, declares c → trueOf c) :
    declares claim ∧ trueOf claim := ⟨profession,veracity _ profession⟩

/-- III.75.1, co.. Aquinas expressly grounds faith here in divine authority and cites Cyril on Luke 22. The account of the formal ground of faith in II–II.1.3 applies. The affirmative premise that this particular claim rests on revelation is explicit. -/
theorem the_truth_of_the_eucharistic_assertion_can_be_affirmed_from_divine_testimony_without_sensory_access_to_its_object
    {C G : Type}
    (claim : C)
    (firstTruth : G)
    (believed trueOf seen : C → Prop)
    (ground : C → G)
    (assent : believed claim)
    (invisible : ¬ seen claim)
    (authority : ∀ c, believed c → ground c = firstTruth)
    (veracity : ∀ c, ground c = firstTruth → trueOf c) :
    (trueOf claim ∧ ¬ seen claim) ∧ ¬ (∀ c, trueOf c → seen c) := by
  have noFalse := Aquinas.ObjectOfFaith.faith_excludes_false believed trueOf ground firstTruth authority veracity
  have gift : trueOf claim := Classical.byContradiction (fun denial => noFalse claim denial assent)
  exact ⟨⟨gift,invisible⟩,fun h => invisible (h _ gift)⟩

end Aquinas.FaithInTheInstitutionAndTheModeOfBodilyPresence
