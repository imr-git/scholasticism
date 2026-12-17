import Scholasticism.Lombard.FaithInTheMediatorAndHopeArguments
namespace Lombard

/-- III.27.3–4 and 7, expressly invoking the account of charity in I.17.1. The two directions have distinct premises. SCTA pl-l3d27c2-d1e115, pl-l3d27c2-d1e118, pl-l3d27c3-d1e115, pl-l3d27c3-d1e118, pl-l3d27c3-d1e121, pl-l3d27c3-d1e125, pl-l3d27c4-d1e115, pl-l3d27c4-d1e118. -/
theorem charitable_neighbor_love_reaches_god_and_failure_to_love_the_neighbor_excludes_it {Person Object : Type}
    (lover : Person)
    (neighbor charity god : Object)
    (loves : Person → Object → Prop)
    (reflection : ∀ p, loves p neighbor → loves p charity)
    (identity : charity = god)
    (johannine : ∀ p, loves p god → loves p neighbor) :
    (loves lover neighbor → loves lover god) ∧ (¬ loves lover neighbor → ¬ loves lover god) := by
  exact ⟨fun h => loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading lover neighbor charity god loves h reflection identity, fun fails divine => fails (johannine lover divine)⟩

/-- III.27.6–7. A precept can make the end known and guide the runner before full fulfillment. SCTA pl-l3d27c6-d1e115, pl-l3d27c6-d1e118, pl-l3d27c6-d1e128, pl-l3d27c6-d1e156, pl-l3d27c6-d1e162. -/
theorem a_command_can_direct_the_wayfarer_before_its_full_measure_is_reached {Person : Type}
    (runner : Person)
    (given knowsGoal advances complete : Person → Prop)
    (running : advances runner)
    (goalRequired : ∀ p, advances p → knowsGoal p)
    (instructionRequired : ∀ p, knowsGoal p → given p)
    (remaining : ¬ complete runner) :
    (given runner ∧ knowsGoal runner ∧ advances runner) ∧ ¬ (∀ p, advances p → complete p) := by
  have knows := goalRequired runner running
  exact ⟨⟨instructionRequired runner knows, knows, running⟩,
    fun identity => remaining (identity runner running)⟩

/-- III.28.1. An inclusive command generates an obligation of care even without a separate command for that constituent. SCTA pl-l3d28c1-d1e115, pl-l3d28c1-d1e118, pl-l3d28c1-d1e121, pl-l3d28c1-d1e140, pl-l3d28c1-d1e152, pl-l3d28c1-d1e158, pl-l3d28c1-d1e170. -/
theorem a_command_to_love_the_whole_neighbor_reaches_the_neighbors_body_without_another_precept {Part : Type}
    (body soul : Part)
    (inNeighbor due separatePrecept : Part → Prop)
    (whole : inNeighbor body ∧ inNeighbor soul)
    (care : ∀ p, inNeighbor p → due p)
    (unspecified : ¬ separatePrecept body) :
    (due body ∧ due soul) ∧ ¬ (∀ p, due p → separatePrecept p) := by
  have corporal := care body whole.1
  exact ⟨⟨corporal, care soul whole.2⟩, fun required => unspecified (required body corporal)⟩

/-- III.28.2–4. The reciprocal criterion reaches a giver of mercy who does not currently need the recipient’s help. SCTA pl-l3d28c2-d1e115, pl-l3d28c3-d1e112, pl-l3d28c3-d1e127, pl-l3d28c4-d1e112. -/
theorem mercy_received_extends_neighbor_love_beyond_those_to_whom_a_person_can_currently_give {Agent : Type}
    (angel human : Agent)
    (helps needsFrom neighbor : Agent → Agent → Prop)
    (ministry : helps angel human)
    (reciprocal : ∀ a b, helps a b → neighbor b a)
    (noNeed : ¬ needsFrom angel human) :
    neighbor human angel ∧ ¬ (∀ a b, neighbor a b → needsFrom b a) := by
  have other := reciprocal angel human ministry
  exact ⟨other, fun narrow => noNeed (narrow human angel other)⟩

/-- III.27. The same agent naturally loves himself and chooses a harmful end. SCTA pl-l3d27c5-d1e131, pl-l3d27c5-d1e143, pl-l3d27c5-d1e152. -/
theorem natural_self_love_can_coexist_with_self_harm_in_the_choice_of_an_end {Agent : Type}
    (sinner : Agent)
    (lovesSelfNaturally aimsAtInjustice harmsSelf : Agent → Prop)
    (nature : lovesSelfNaturally sinner)
    (disorder : aimsAtInjustice sinner)
    (effect : ∀ a, aimsAtInjustice a → harmsSelf a) :
    (∃ a, lovesSelfNaturally a ∧ harmsSelf a) ∧ ¬ (∀ a, lovesSelfNaturally a → ¬ harmsSelf a) := by
  have harm := effect sinner disorder
  exact ⟨⟨sinner, nature, harm⟩, fun inference => inference sinner nature harm⟩

/-- III.28. The divine benefactor disproves an unqualified move from benefitting us to classification under the neighbor commandment. SCTA pl-l3d28c3-d1e130, pl-l3d28c3-d1e142. -/
theorem the_benefactor_criterion_for_neighbor_love_is_restricted_by_the_distinction_of_precepts {Object : Type}
    (god humanBenefactor : Object)
    (benefits withinNeighborPrecept : Object → Prop)
    (source : benefits god)
    (divinePrecept : ¬ withinNeighborPrecept god)
    (service : benefits humanBenefactor ∧ withinNeighborPrecept humanBenefactor) :
    ¬ (∀ p, benefits p → withinNeighborPrecept p) ∧ god ≠ humanBenefactor := by
  exact ⟨fun unqualified => divinePrecept (unqualified god source), fun h => divinePrecept (h ▸ service.2)⟩

/-- III.27. Book III recalls the identification defended by the greatest-gift argument in I.17. SCTA pl-l3d27c3-d1e118, pl-l3d27c3-d1e121, pl-l3d27c3-d1e125, pl-l3d27c4-d1e118. -/
theorem one_supreme_gift_is_the_principle_of_love_for_both_god_and_neighbor {Gift Object : Type}
    (charity spirit : Gift)
    (god neighbor : Object)
    (principle : Object → Gift)
    (greater : Gift → Gift → Prop)
    (first : ∀ g, ¬ greater g charity)
    (second : ∀ g, ¬ greater g spirit)
    (uniqueRank : charity ≠ spirit → greater charity spirit ∨ greater spirit charity)
    (oneLove : principle god = charity)
    (neighborLove : principle neighbor = charity)
    (objects : god ≠ neighbor) :
    (∃ x y, x ≠ y ∧ principle x = spirit ∧ principle y = spirit) ∧ charity = spirit := by
  have identity := (two_unsurpassed_gifts_are_identical_if_distinct_gifts_admit_strict_comparison charity spirit greater first second).2 uniqueRank
  exact ⟨⟨god, neighbor, objects, oneLove.trans identity, neighborLove.trans identity⟩, identity⟩

/-- III.27. Augustine tentatively connects the two historical givings with distinct objects of two precepts. SCTA pl-l3d27c4-d1e115, pl-l3d27c4-d1e118, pl-l3d27c4-d1e121. -/
theorem two_givings_can_signify_two_precepts_without_requiring_a_second_spirit {Occasion Gift Object : Type}
    (earth heaven : Occasion)
    (spirit : Gift)
    (god neighbor : Object)
    (givenAt : Occasion → Gift)
    (commendsLoveOf : Occasion → Object)
    (distinct : earth ≠ heaven)
    (first : givenAt earth = spirit)
    (second : givenAt heaven = spirit)
    (earthly : commendsLoveOf earth = neighbor)
    (heavenly : commendsLoveOf heaven = god)
    (objects : neighbor ≠ god) :
    (∃ x y, x ≠ y ∧ givenAt x = givenAt y) ∧ commendsLoveOf earth ≠ commendsLoveOf heaven := by
  have one := two_givings_of_the_spirit_need_not_be_two_personal_gifts earth heaven spirit givenAt distinct first second
  exact ⟨one, fun same => objects (earthly.symm.trans (same.trans heavenly))⟩

/-- III.27. The as-yourself precept is read through the end for which oneself ought to be loved. SCTA pl-l3d27c5-d1e118, pl-l3d27c5-d1e127. -/
theorem the_standard_for_loving_oneself_in_the_good_transfers_to_the_neighbors_good {Good : Type}
    (fault : Good)
    (properForSelf properForNeighbor : Good → Prop)
    (standard : ∀ g, properForNeighbor g ↔ properForSelf g)
    (evil : ¬ properForSelf fault) :
    ¬ properForNeighbor fault ∧ (∀ g, properForSelf g → properForNeighbor g) := by
  exact ⟨fun h => evil ((standard fault).1 h), fun g h => (standard g).2 h⟩

/-- III.27. Matthew 22:37 gives heart, soul and mind. Lombard maps them to intellect, will and memory, then uses Augustines reference of every thought, the entire life and understanding to God as excluding a reserved part of human life. SCTA pl-l3d27c5-d1e167. -/
theorem referring_the_whole_intellect_will_and_memory_to_god_leaves_no_act_of_these_powers_outside_the_command {Act Faculty : Type}
    (intellect will memory : Faculty)
    (power : Act → Faculty)
    (refersToGod : Act → Prop)
    (rangeOfActs : ∀ x, power x = intellect ∨ power x = will ∨ power x = memory)
    (understanding : ∀ x, power x = intellect → refersToGod x)
    (volition : ∀ x, power x = will → refersToGod x)
    (recollection : ∀ x, power x = memory → refersToGod x) :
    (∀ x, refersToGod x) ∧ ¬ (∃ x, ¬ refersToGod x) := by
  have all : ∀ x, refersToGod x := by
    intro x
    rcases rangeOfActs x with knowing | willing | remembering
    · exact understanding x knowing
    · exact volition x willing
    · exact recollection x remembering
  exact ⟨all, fun ⟨x, withheld⟩ => withheld (all x)⟩

/-- III.27. Lombard reports those who call loving God for himself and loving with every power two modes. The range of powers and the intended end specify independent conditions in the analysis. SCTA pl-l3d27c5-d1e167. -/
theorem the_extent_of_love_through_all_ones_powers_and_the_end_for_which_god_is_loved_are_distinct_questions {Act Aim : Type}
    (act other : Act)
    (god ulterior : Aim)
    (aim : Act → Aim)
    (withinScope : Act → Prop)
    (coverage : ∀ x, withinScope x)
    (direct : aim act = god)
    (instrumental : aim other = ulterior)
    (ends : ulterior ≠ god) :
    (withinScope act ∧ aim act = god) ∧ (withinScope other ∧ aim other ≠ god) ∧ ¬ (∀ x, withinScope x → aim x = god) := by
  have different : aim other ≠ god := fun equal => ends (instrumental.symm.trans equal)
  exact ⟨⟨coverage act, direct⟩, ⟨coverage other, different⟩, fun sufficient => different (sufficient other (coverage other))⟩

/-- III.27. Augustine limits which objects of use are to be loved. A fellow participant is referred with us to God; a dependent good such as the body calls for care through us. Mere usefulness does not satisfy either condition. SCTA pl-l3d27c8-d1e118. -/
theorem fellowship_in_the_end_and_entrusted_bodily_care_give_two_different_reasons_for_loving_created_goods {Object : Type}
    (neighbor body tool : Object)
    (usable sharesEnd needsCare loved : Object → Prop)
    (objects : usable neighbor ∧ usable body ∧ usable tool)
    (fellow : sharesEnd neighbor)
    (entrusted : needsCare body)
    (mereUse : ¬ sharesEnd tool ∧ ¬ needsCare tool)
    (ruleOfLove : ∀ x, usable x → (loved x ↔ sharesEnd x ∨ needsCare x)) :
    (loved neighbor ∧ loved body) ∧ (usable tool ∧ ¬ loved tool) ∧ ¬ (∀ x, usable x → loved x) := by
  have friend := (ruleOfLove neighbor objects.1).2 (Or.inl fellow)
  have bodily := (ruleOfLove body objects.2.1).2 (Or.inr entrusted)
  have neither : ¬ loved tool := fun h => ((ruleOfLove tool objects.2.2).1 h).elim mereUse.1 mereUse.2
  exact ⟨⟨friend, bodily⟩, ⟨objects.2.2, neither⟩, fun all => neither (all tool objects.2.2)⟩

/-- III.27. The Master opens the account of charity in Christ by taking up his preceding exclusion of the virtues of faith and hope. The inward love of his humanity is exhibited by his voluntary gift for others. SCTA pl-l3d27c1-d1e115. -/
theorem christs_outward_gift_of_life_can_exhibit_human_charity_while_the_virtues_of_faith_and_hope_are_absent {Person Good : Type}
    (christ : Person)
    (fruition resurrection : Good)
    (possesses expects : Person → Good → Prop)
    (seesClearly faithVirtue hopeVirtue humanCharity givesLife manifestsCharity : Person → Prop)
    (known : seesClearly christ)
    (future : expects christ resurrection)
    (enjoys : possesses christ fruition)
    (bodily : ¬ possesses christ resurrection)
    (faith : ∀ p, faithVirtue p → ¬ seesClearly p)
    (hope : ∀ p, hopeVirtue p → ¬ possesses p fruition)
    (love : humanCharity christ)
    (gift : givesLife christ)
    (exhibition : ∀ p, humanCharity p → givesLife p → manifestsCharity p) :
    (humanCharity christ ∧ manifestsCharity christ) ∧ (¬ faithVirtue christ ∧ ¬ hopeVirtue christ) ∧ ¬ (∀ p, manifestsCharity p → faithVirtue p ∧ hopeVirtue p) := by
  have earlier := present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds christ fruition resurrection possesses expects seesClearly faithVirtue hopeVirtue known future enjoys bodily faith hope
  have shown := exhibition christ love gift
  exact ⟨⟨love,shown⟩,earlier.1,fun universal => earlier.1.1 (universal christ shown).1⟩

/-- III.27. The gift includes those with whom enmity still exists at the time of the Passion. This excludes restricting the direct recipients to people already in friendship. SCTA pl-l3d27c1-d1e115. -/
theorem giving_ones_life_for_a_person_still_hostile_excludes_a_restriction_to_persons_already_friendly {Time : Type}
    (before after : Time)
    (loved sinful hostile reconciled receivesGift : Time → Prop)
    (abiding : ∀ t, loved t)
    (oldFault : sinful before)
    (enmity : ∀ t, sinful t → hostile t)
    (newPeace : reconciled after)
    (restored : ∀ t, reconciled t → ¬ hostile t)
    (death : receivesGift before) :
    (receivesGift before ∧ loved before ∧ hostile before) ∧ (loved after ∧ ¬ hostile after) ∧ ¬ (∀ t, receivesGift t → ¬ hostile t) := by
  have history := reconciliation_can_end_human_enmity_while_divine_love_precedes_and_survives_it before after loved sinful hostile reconciled abiding oldFault enmity newPeace restored
  exact ⟨⟨death,history.1⟩,history.2,fun restrict => restrict before death history.1.2⟩

/-- III.27. The action gives an example of charity to followers. Augustine specifies the scope of the imitation in Tractate 84.2: the martyr can give life for a brother without thereby acquiring Christ’s other powers. SCTA pl-l3d27c1-d1e115. -/
theorem a_martyr_can_imitate_the_gift_of_life_without_sharing_power_to_resume_life_or_remit_sins_by_that_death {Person : Type}
    (christ martyr : Person)
    (givesLife resumesAtWill remitsOtherSinsByDeath : Person → Prop)
    (passion : givesLife christ)
    (imitation : givesLife martyr)
    (power : resumesAtWill christ)
    (dependence : ¬ resumesAtWill martyr)
    (redemption : remitsOtherSinsByDeath christ)
    (limit : ¬ remitsOtherSinsByDeath martyr) :
    (givesLife christ ∧ givesLife martyr) ∧ (remitsOtherSinsByDeath christ ∧ ¬ remitsOtherSinsByDeath martyr) ∧ ¬ (∀ p, givesLife p → resumesAtWill p) ∧ ¬ (∀ p, givesLife p → remitsOtherSinsByDeath p) := by
  have earlier := the_martyrs_laying_down_of_life_does_not_entail_power_to_take_it_up_at_will christ martyr givesLife resumesAtWill passion imitation power dependence
  exact ⟨⟨passion,imitation⟩,⟨redemption,limit⟩,earlier.2.2,fun all => limit (all martyr imitation)⟩

/-- III.27. Augustine requires knowledge of the goal for running rightly and asks how the goal would have been known without being shown by precepts. These necessary conditions are compatible with a second person receiving the same teaching and failing to run. In Philippians 3:12–15 the one already perfect as a runner disclaims completed attainment. SCTA pl-l3d27c6-d1e156, pl-l3d27c6-d1e162. -/
theorem augustines_runners_need_to_know_the_end_but_showing_the_same_end_to_two_people_does_not_make_them_both_run {Person : Type}
    (runner hearer : Person)
    (given knowsGoal complete : Person → Prop)
    (different : hearer ≠ runner)
    (knows : knowsGoal runner)
    (otherKnows : knowsGoal hearer)
    (teaching : ∀ x, knowsGoal x → given x)
    (unfinished : ¬ complete runner) :
    ∃ advances : Person → Prop, (∀ x, advances x → knowsGoal x) ∧ (given runner ∧ advances runner ∧ ¬ complete runner) ∧ (given hearer ∧ knowsGoal hearer ∧ ¬ advances hearer) ∧ ¬ (∀ x, knowsGoal x → advances x) := by
  let advances : Person → Prop := fun x => x = runner
  have motion : advances runner := rfl
  have requirement : ∀ x, advances x → knowsGoal x := by
    intro x moving
    change x = runner at moving
    exact moving.symm ▸ knows
  have result := a_command_can_direct_the_wayfarer_before_its_full_measure_is_reached runner given knowsGoal advances complete motion requirement teaching unfinished
  have atRest : ¬ advances hearer := different
  exact ⟨advances,requirement,⟨result.1.1,result.1.2.2,unfinished⟩,⟨teaching hearer otherKnows,otherKnows,atRest⟩,fun all => atRest (all hearer otherKnows)⟩

/-- III.27. Augustine explicitly distinguishes what succeeds faith and hope from what happens to charity already held. Lombard excerpts and reorders the sentences. He gives remaining carnal desire, even restrained in Augustine’s text, as excluding total fulfillment. The soul desires carnally and need not consent to the movement. SCTA pl-l3d27c6-d1e118, pl-l3d27c6-d1e128. -/
theorem the_love_that_is_present_amid_resisted_desire_is_fulfilled_in_vision_while_the_modes_of_believing_and_hoping_cease {Stage : Type}
    (journey arrival : Stage)
    (charity : Stage → Nat)
    (stirred restrained consents full sees possesses believes hopes : Stage → Prop)
    (earlier : 0 < charity journey)
    (growth : charity journey < charity arrival)
    (desire : stirred journey)
    (restraint : restrained journey)
    (withheld : ∀ s, restrained s → ¬ consents s)
    (incomplete : ∀ s, stirred s → ¬ full s)
    (fulfilled : full arrival)
    (vision : sees arrival)
    (fruition : possesses arrival)
    (faith : ∀ s, believes s → ¬ sees s)
    (hope : ∀ s, hopes s → ¬ possesses s) :
    (0 < charity journey ∧ stirred journey ∧ ¬ consents journey ∧ ¬ full journey) ∧ (0 < charity arrival ∧ full arrival ∧ ¬ stirred arrival ∧ ¬ believes arrival ∧ ¬ hopes arrival) ∧ journey ≠ arrival ∧ ¬ (∀ s, 0 < charity s → (believes s ∨ hopes s)) := by
  have greater : 0 < charity arrival := Nat.lt_trans earlier growth
  have noFaith : ¬ believes arrival := fun h => faith arrival h vision
  have noHope : ¬ hopes arrival := fun h => hope arrival h fruition
  have partialLove := incomplete journey desire
  refine ⟨⟨earlier,desire,withheld journey restraint,partialLove⟩,⟨greater,fulfilled,fun h => incomplete arrival h fulfilled,noFaith,noHope⟩,?_,?_⟩
  · exact fun same => partialLove (same.symm ▸ fulfilled)
  · exact fun all => (all arrival greater).elim noFaith noHope

/-- III.27. In Augustine John 65.2 the physician seeks health for the sick and aims to expel the disease. The Master applies the same structure to Christ’s love of people who were to have God, and to the disciple’s care for another. The relevant present property and the intended future good need not coincide. SCTA pl-l3d27c7-d1e115. -/
theorem the_physician_and_the_friend_can_seek_a_good_for_another_person_who_does_not_yet_possess_it {Person Good : Type}
    (physician patient friend neighbor : Person)
    (health disease divineGood : Good)
    (has : Person → Good → Prop)
    (willsFor removes : Person → Person → Good → Prop)
    (illness : has patient disease)
    (notHealed : ¬ has patient health)
    (medicine : willsFor physician patient health)
    (opposes : removes physician patient disease)
    (intention : ∀ a b g, removes a b g → ¬ willsFor a b g)
    (charity : willsFor friend neighbor divineGood)
    (absentGood : ¬ has neighbor divineGood) :
    (willsFor physician patient health ∧ ¬ willsFor physician patient disease ∧ health ≠ disease) ∧ (willsFor friend neighbor divineGood ∧ ¬ has neighbor divineGood) ∧ ¬ (∀ a b g, willsFor a b g → has b g) ∧ ¬ (∀ g, has patient g → willsFor physician patient g) := by
  have noDisease := intention physician patient disease opposes
  have distinct : health ≠ disease := fun same => notHealed (same.symm ▸ illness)
  exact ⟨⟨medicine,noDisease,distinct⟩,⟨charity,absentGood⟩,fun merelyPresent => absentGood (merelyPresent friend neighbor divineGood charity),fun approves => noDisease (approves disease illness)⟩

end Lombard
