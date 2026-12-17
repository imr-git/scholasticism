import Scholasticism.Aquinas.MoralImputation

namespace Aquinas.ThePersonTheCommunityAndTheMeasureOfRecompense

/-- I–II.21.3 s.c. and co. Isaiah 3 tells of recompense to the just and unjust. The body and its hand illustrate the further political premise: an act injuring a particular member bears also on the good of the whole, so two distinct grounds for redress are available. -/
theorem a_harm_to_one_member_bears_on_two_distinct_claimants_in_justice {Act Party : Type}
    (member body : Party)
    (deed : Act)
    (part : Party → Party → Prop)
    (harms claim : Act → Party → Prop)
    (distinct : member ≠ body)
    (injury : harms deed member)
    (belongs : part member body)
    (implication : ∀ a p c, harms a p → part p c → harms a c)
    (justice : ∀ a p, harms a p → claim a p) :
    ∃ p c, p ≠ c ∧ claim deed p ∧ claim deed c := by
  have both := Aquinas.MoralImputation.injury_to_a_member_concerns_the_community part harms claim member body deed injury belongs implication justice
  exact ⟨member,body,distinct,both⟩

/-- I–II.21.3 arg. 1, arg. 3 and their replies. When an act is directed to its agent, no second private person need be immediately benefited or harmed. A distinct community can nevertheless be affected through membership. The analogy of justice toward oneself is a separate explanation. -/
theorem a_self_regarding_act_can_reach_another_through_membership_without_a_private_creditor {Act Party : Type}
    (agent polity : Party)
    (deed : Act)
    (member : Party → Party → Prop)
    (direct touches claim : Act → Party → Prop)
    (self : direct deed agent)
    (alone : ∀ p, direct deed p → p = agent)
    (part : member agent polity)
    (different : agent ≠ polity)
    (redundance : ∀ a p c, direct a p → member p c → touches a c)
    (returnDue : ∀ a c, touches a c → claim a c) :
    (¬ (∃ p, direct deed p ∧ p ≠ agent)) ∧ (∃ c, c ≠ agent ∧ ¬ direct deed c ∧ claim deed c) := by
  have other : polity ≠ agent := Ne.symm different
  exact ⟨fun ⟨who,d,n⟩ => n (alone _ d),⟨polity,other,fun d => other (alone _ d),returnDue _ _ (redundance _ _ _ self part)⟩⟩

/-- I–II.21.3 co. The immediate claim may belong to the body politic. Its members then have a claim considered as participants in its good. This reverses the direction of explanation in the case of a particular person injured. -/
theorem directing_a_work_to_the_whole_accounts_for_its_secondary_bearing_on_each_member {Act Party : Type}
    (polity member : Party)
    (act : Act)
    (belongs : Party → Party → Prop)
    (direct beneficiaries owed : Act → Party → Prop)
    (commonWork : direct act polity)
    (participant : belongs member polity)
    (reaches : ∀ a c, direct a c → beneficiaries a c)
    (participates : ∀ a c p, beneficiaries a c → belongs p c → beneficiaries a p)
    (recompense : ∀ a p, beneficiaries a p → owed a p) :
    owed act polity ∧ (∀ p, belongs p polity → owed act p) ∧ owed act member := by
  have whole := reaches _ _ commonWork
  have parts : ∀ p, belongs p polity → owed act p := fun p b => recompense _ _ (participates _ _ _ whole b)
  exact ⟨recompense _ _ whole,parts,parts _ participant⟩

/-- I–II.21.3 arg. 2 and ad 2. The owner ordinarily disposes of what belongs to him, but the objector omits the duties attaching to membership and to the use of resources for the common good. Human mastery of acts likewise leaves communal accountability possible. -/
theorem mastery_over_a_resource_can_coexist_with_a_duty_of_service_to_the_community {Party Resource : Type}
    (agent polity : Party)
    (provision : Resource)
    (owns : Party → Resource → Prop)
    (entrusted misuses answerable : Party → Resource → Party → Prop)
    (ownership : owns agent provision)
    (service : entrusted agent provision polity)
    (disposal : misuses agent provision polity)
    (liability : ∀ p r c, entrusted p r c → misuses p r c → answerable p r c) :
    answerable agent provision polity ∧ ¬ (∀ p r c, owns p r → ¬ answerable p r c) := by
  have due := liability _ _ _ service disposal
  exact ⟨due,fun rule => rule _ _ _ ownership due⟩

/-- I–II.21.4 arg. 1 and ad 1. Job 35 denies that a person enriches or injures God in himself. Honors due from an agent depend on keeping the order God establishes. Two courses with the same divine perfection can differ in this respect. -/
theorem observing_or_violating_an_established_order_can_vary_while_the_divine_good_remains_unchanged {Course State : Type}
    (obedience offense : Course)
    (perfection : Course → State)
    (keeps rendersHonor : Course → Prop)
    (unchanged : perfection obedience = perfection offense)
    (responses : keeps obedience ∧ ¬ keeps offense)
    (orderOfHonor : ∀ c, rendersHonor c ↔ keeps c) :
    (rendersHonor obedience ∧ ¬ rendersHonor offense) ∧ ¬ (∀ a b, perfection a = perfection b → (rendersHonor a ↔ rendersHonor b)) := by
  have yes := (orderOfHonor _).2 responses.1
  have no : ¬ rendersHonor offense := fun h => responses.2 ((orderOfHonor _).1 h)
  exact ⟨⟨yes,no⟩,fun rule => no ((rule _ _ unchanged).1 yes)⟩

/-- I–II.21.4 arg. 2 and ad 2. Isaiah’s axe and saw mark dependence on a principal agent. For the human agent, divine motion can preserve an open secondary cause whose act is free and imputable. The purely instrumental inference to absence of responsibility then fails. -/
theorem a_secondary_agent_can_be_moved_by_god_and_act_by_free_choice_in_the_same_deed {Act Cause : Type}
    (human : Cause)
    (act : Act)
    (openCause : Cause → Prop)
    (governs produces : Cause → Act → Prop)
    (contingent necessary : Act → Prop)
    (chooses imputed : Cause → Act → Prop)
    (openWill : openCause human)
    (moved : governs human act)
    (exercise : produces human act)
    (mode : ∀ c a, openCause c → governs c a → produces c a → contingent a)
    (incompatible : ∀ a, contingent a → ¬ necessary a)
    (ownChoice : chooses human act)
    (responsibility : ∀ c a, chooses c a → imputed c a) :
    (governs human act ∧ contingent act ∧ ¬ necessary act) ∧ (imputed human act ∧ ¬ (∀ c a, governs c a → ¬ imputed c a)) := by
  have preserved := Aquinas.MoralNecessity.providence_preserves_contingent_agency openCause governs produces contingent necessary human act openWill moved exercise mode incompatible
  have owned := responsibility _ _ ownChoice
  exact ⟨⟨moved,preserved⟩,owned,fun rule => rule _ _ moved owned⟩

/-- I–II.21.4 arg. 3, s.c., co. and ad 3. Ecclesiastes 12:14 places every good or evil deed under judgment. A political community has a limited claim on a person. The government of the whole order extends to rational acts outside that political scope. -/
theorem the_ruler_of_the_whole_judges_an_act_even_where_the_polity_has_no_corresponding_claim {Act Ruler : Type}
    (god : Ruler)
    (privateAct : Act)
    (governs cares : Ruler → Prop)
    (concernsAll civic moral : Act → Prop)
    (judges : Ruler → Act → Prop)
    (rule : governs god)
    (care : ∀ p, governs p → cares p)
    (act : moral privateAct)
    (universal : ∀ a, moral a → concernsAll a)
    (limited : ¬ civic privateAct)
    (justice : ∀ p a, cares p → concernsAll a → judges p a) :
    (judges god privateAct ∧ ¬ civic privateAct) ∧ ¬ (∀ a, judges god a → civic a) := by
  have j := Aquinas.MoralImputation.divine_government_and_moral_recompense governs cares concernsAll judges god privateAct rule care (universal _ act) justice
  exact ⟨⟨j,limited⟩,fun all => limited (all _ j)⟩

/-- I–II.21.4 co. and ad 3. The objection denies that all deeds actually bear an intended reference to God. Universal obligation concerns what ought to be referred. A bad choice incapable of that order can fail in the very honor the agent owes. -/
theorem failure_to_refer_a_deed_to_god_can_itself_violate_the_order_owed_to_the_ultimate_end {Act : Type}
    (offense : Act)
    (due referred referable honors : Act → Prop)
    (allDue : ∀ a, due a)
    (badEnd : ¬ referable offense)
    (condition : ∀ a, referred a → referable a)
    (standard : ∀ a, due a → honors a → referred a) :
    (due offense ∧ ¬ referred offense ∧ ¬ honors offense) ∧ ¬ (∀ a, due a → referred a) := by
  have missed : ¬ referred offense := fun r => badEnd (condition _ r)
  exact ⟨⟨allDue _,missed,fun h => missed (standard _ (allDue _) h)⟩,fun rule => missed (rule _ (allDue _))⟩

end Aquinas.ThePersonTheCommunityAndTheMeasureOfRecompense
