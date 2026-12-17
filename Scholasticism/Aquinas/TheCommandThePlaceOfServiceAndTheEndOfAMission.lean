import Scholasticism.Aquinas.TheSoughtDoorAndTheConditionOfTheOrganOfSense

namespace Aquinas.Prima

/-- ST I. 112.1, arg. 1 Where an intellect acts. -/
theorem the_exclusion_of_every_local_mission_requires_all_intellectually_directed_acts_to_be_acts_of_contemplation
    (Act Place : Type)
    (command : Act)
    (site : Place)
    (intellectual contemplative : Act → Prop)
    (located : Act → Place → Prop)
    (direction : intellectual command)
    (executed : located command site)
    (abstraction : ∀ x p, contemplative x → ¬ located x p)
    : (intellectual command ∧ ¬ contemplative command) ∧ ¬ (∀ x, intellectual x → contemplative x) := by
  have n := fun h => abstraction _ _ h executed
  exact ⟨⟨direction,n⟩,fun rule => n (rule _ direction)⟩

/-- ST I. 112.1, arg. 2 A place fitting a dignity. -/
theorem loss_of_the_empyrean_seat_would_imply_loss_of_dignity_only_if_dignity_required_occupying_it
    (Occasion : Type)
    (court errand : Occasion)
    (seated dignified : Occasion → Prop)
    (throne : seated court ∧ dignified court)
    (abroad : ¬ seated errand ∧ dignified errand)
    : (dignified court ∧ dignified errand ∧ court ≠ errand) ∧ ¬ (∀ t, dignified t → seated t) := by
  exact ⟨⟨throne.2,abroad.2,fun e => abroad.1 (e ▸ throne.1)⟩,fun r => abroad.1 (r _ abroad.2)⟩

/-- ST I. 112.1, arg. 3 The scribe and the artisan in Sirach. -/
theorem the_scribes_need_for_leisure_cannot_be_inferred_for_every_minister_without_a_common_condition_on_attention
    (Worker : Type)
    (artisan minister : Worker)
    (occupied senseDiverted hindered : Worker → Prop)
    (work : occupied artisan ∧ occupied minister)
    (contrast : senseDiverted artisan ∧ ¬ senseDiverted minister)
    (harm : ∀ w, occupied w → senseDiverted w → hindered w)
    (condition : ∀ w, occupied w → hindered w → senseDiverted w)
    : (hindered artisan ∧ ¬ hindered minister) ∧ ¬ (∀ w, occupied w → hindered w) := by
  have n := fun h => contrast.2 (condition _ work.2 h)
  exact ⟨⟨harm _ work.1 contrast.1,n⟩,fun r => n (r _ work.2)⟩

/-- ST I. 112.1, arg. 4 Who is greater at table. -/
theorem the_one_who_serves_in_lukes_supper_discourse_supplies_a_test_of_rank_inferred_from_service
    (Agent : Type)
    (lord disciple : Agent)
    (serves greater : Agent → Agent → Prop)
    (supper : serves lord disciple)
    (dignity : greater lord disciple)
    (order : ∀ x y, greater x y → ¬ greater y x)
    : (serves lord disciple ∧ ¬ greater disciple lord) ∧ ¬ (∀ x y, serves x y → greater y x) := by
  exact ⟨⟨supper,order _ _ dignity⟩,fun r => order _ _ dignity (r _ _ supper)⟩

/-- ST I. 112.1, s. c. The promised guide and the land prepared. -/
theorem the_promised_guide_in_exodus_establishes_a_messenger_while_identifying_a_created_spirit_requires_a_further_reading
    (Agent : Type)
    (joshua spirit : Agent)
    (sent guides enters : Agent → Prop)
    (angelic : Agent → Prop)
    (prepared : ∀ x, guides x → enters x)
    (divineReading : sent spirit ∧ guides spirit ∧ angelic spirit)
    (historical : sent joshua ∧ guides joshua ∧ ¬ angelic joshua)
    : (enters spirit ∧ enters joshua ∧ spirit ≠ joshua) ∧ (∃ x, sent x ∧ angelic x) ∧ ¬ (∀ x, sent x → guides x → angelic x) := by
  exact ⟨⟨prepared _ divineReading.2.1,prepared _ historical.2.1,fun e => historical.2.2 (e ▸ divineReading.2.2)⟩,⟨spirit,divineReading.1,divineReading.2.2⟩,fun r => historical.2.2 (r _ historical.1 historical.2.1)⟩

/-- ST I. 112.1, co. From a new application of power to ministry. -/
theorem an_angel_begins_to_be_present_at_the_body_of_its_new_charge_and_acts_for_the_end_of_the_one_who_sends_it
    (Agent Charge Place : Type)
    (angel god : Agent)
    (charge : Charge)
    (site : Place)
    (authorized ordered : Charge → Agent → Prop)
    (performs : Agent → Charge → Prop)
    (ministry : Charge → Prop)
    (prior now sent : Agent → Place → Prop)
    (action : performs angel charge)
    (command : authorized charge god)
    (purpose : ordered charge god)
    (servant : ∀ x c, performs x c → authorized c god → ordered c god → ministry c)
    (movement : ¬ prior angel site ∧ now angel site)
    (commission : ∀ x p, authorized charge god → ¬ prior x p → now x p → sent x p)
    : (sent angel site ∧ ¬ prior angel site ∧ now angel site) ∧ ministry charge := by
  have serve := the_minister_acts_under_another_and_for_anothers_end Agent Charge angel god charge authorized ordered performs ministry action command purpose servant
  exact ⟨⟨commission _ _ command movement.1 movement.2,movement⟩,serve⟩

/-- ST I. 112.1, co. Two senses of beginning to be present. -/
theorem personal_origin_and_a_new_mode_at_an_occupied_destination_leave_a_divine_mission_distinct_from_a_first_local_presence
    (Agent Place : Type)
    (father son angel : Agent)
    (world : Place)
    (origin : Agent → Agent → Prop)
    (wasThere visibleBefore visibleNow : Agent → Place → Prop)
    (mission : Agent → Agent → Place → Prop)
    (birth : origin son father)
    (presence : wasThere son world)
    (newMode : ¬ visibleBefore son world ∧ visibleNow son world)
    (term : ∀ p q d, origin p q → ¬ visibleBefore p d → visibleNow p d → mission q p d)
    (commissioned : mission father angel world)
    (limited : ¬ wasThere angel world)
    : (mission father son world ∧ wasThere son world) ∧ (mission father angel world ∧ ¬ wasThere angel world) ∧ son ≠ angel := by
  have h := personal_origin_and_new_visibility_are_jointly_sufficient_at_a_destination_already_occupied Agent Place father son world origin wasThere visibleBefore visibleNow mission birth presence newMode term
  exact ⟨h.1,⟨commissioned,limited⟩,fun e => limited (e ▸ h.1.2)⟩

/-- ST I. 112.1, ad 1 The domain of an object of thought. -/
theorem an_embodied_thinker_can_remain_in_the_world_while_grasping_an_eternal_object_and_direct_a_second_act_to_a_place
    (Agent Act Place : Type)
    (thinker : Agent)
    (thought deed : Act)
    (site : Place)
    (embodied : Agent → Prop)
    (considers directs : Agent → Act → Prop)
    (located : Act → Place → Prop)
    (life : embodied thinker)
    (inward : considers thinker thought ∧ ¬ located thought site)
    (outward : directs thinker deed ∧ located deed site)
    : (embodied thinker ∧ considers thinker thought ∧ directs thinker deed) ∧ thought ≠ deed ∧ ¬ (∀ x, directs thinker x → ¬ located x site) := by
  exact ⟨⟨life,inward.1,outward.1⟩,(fun e => inward.2 (e ▸ outward.2)),fun r => r _ outward.1 outward.2⟩

/-- ST I. 112.1, ad 2 The king away from his throne. -/
theorem leaving_a_throne_preserves_the_kings_dignity_when_the_office_is_held_while_the_fitting_seat_is_unoccupied
    (Occasion : Type)
    (seated away : Occasion)
    (office throne dignity fitting : Occasion → Prop)
    (reign : office seated ∧ office away)
    (presence : throne seated ∧ ¬ throne away)
    (king : ∀ t, office t → dignity t)
    (congruity : ∀ t, office t → fitting t)
    : (dignity seated ∧ dignity away ∧ fitting away) ∧ ¬ (∀ t, dignity t → throne t) ∧ seated ≠ away := by
  exact ⟨⟨king _ reign.1,king _ reign.2,congruity _ reign.2⟩,(fun r => presence.2 (r _ (king _ reign.2))),(fun e => presence.2 (e ▸ presence.1))⟩

/-- ST I. 112.1, ad 3 Gregory’s argument from the source of a message. -/
theorem the_messenger_who_enlightens_the_ignorant_must_retain_access_to_the_light_on_which_that_service_depends
    (Occasion : Type)
    (mission : Occasion)
    (outward enlightens beholds : Occasion → Prop)
    (charge : outward mission ∧ enlightens mission)
    (dependence : ∀ t, ¬ beholds t → ¬ enlightens t)
    : (outward mission ∧ beholds mission) ∧ ¬ (∀ t, outward t → ¬ beholds t) := by
  classical
  have h : beholds mission := by by_contra n; exact dependence _ n charge.2
  exact ⟨⟨charge.1,h⟩,fun r => r _ charge.1 h⟩

/-- ST I. 112.1, ad 4 Principal and secondary beneficiaries. -/
theorem service_for_a_person_can_be_principally_due_to_god_without_reversing_the_natural_order_of_the_two_creatures
    (Agent : Type)
    (god angel human : Agent)
    (serves helps higher esteems : Agent → Agent → Prop)
    (commission : serves angel god ∧ helps angel human)
    (rank : higher angel human)
    (strict : ∀ a b, higher a b → ¬ higher b a)
    (esteem : esteems angel human ∧ esteems human angel)
    : (serves angel god ∧ helps angel human ∧ ¬ higher human angel) ∧ ¬ (∀ a b, esteems a b → higher b a) := by
  have n := strict _ _ rank
  exact ⟨⟨commission.1,commission.2,n⟩,fun r => n (r _ _ esteem.1)⟩

end Aquinas.Prima
