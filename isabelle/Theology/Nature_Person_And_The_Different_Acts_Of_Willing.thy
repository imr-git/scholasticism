theory Nature_Person_And_The_Different_Acts_Of_Willing
  imports Being_And_Will
begin

lemma divine_command_excludes_a_human_will_if_every_will_must_be_an_unmoved_first_mover:
  fixes human :: "'w"
    and movedByDivine will :: "'w \<Rightarrow> bool"
  assumes "movedByDivine human"
    "\<forall> w. will w \<longrightarrow> \<not> movedByDivine w"
  shows "\<not> will human"
  using assms by blast

lemma the_divinely_moved_willing_of_the_saints_refutes_the_rule_that_being_moved_by_god_removes_human_willing:
  fixes saint christ :: "'p"
    and godMoves humanWills follows :: "'p \<Rightarrow> bool"
  assumes "godMoves saint \<and> humanWills saint"
    "godMoves christ \<and> follows christ"
    "\<forall> p. follows p \<longrightarrow> humanWills p"
  shows "(godMoves christ \<and> humanWills christ) \<and> \<not> (\<forall> p. godMoves p \<longrightarrow> \<not> humanWills p)"
  using assms by blast

lemma the_instrumental_humanity_lacks_its_own_will_if_every_instrument_is_moved_like_an_inanimate_tool:
  fixes humanity :: "'a"
    and instrument ownWilling :: "'a \<Rightarrow> bool"
  assumes "instrument humanity"
    "\<forall> x. instrument x \<longrightarrow> \<not> ownWilling x"
  shows "\<not> ownWilling humanity"
  using assms by blast

lemma the_kind_of_instrument_determines_whether_it_can_answer_a_principal_mover_through_its_own_will:
  fixes human :: "'a"
    and instrument rational moved ownWilling :: "'a \<Rightarrow> bool"
  assumes "instrument human \<and> rational human"
    "moved human"
    "\<forall> a. instrument a \<longrightarrow> rational a \<longrightarrow> moved a \<longrightarrow> ownWilling a"
  shows "(moved human \<and> ownWilling human) \<and> \<not> (\<forall> a. instrument a \<longrightarrow> \<not> ownWilling a)"
  using assms by blast

lemma the_nonnecessity_of_an_act_would_remove_its_power_from_nature_if_natural_powers_necessitated_all_their_acts:
  fixes choice :: "'a"
    and necessary :: "'a \<Rightarrow> bool"
    and powerNatural :: "bool"
  assumes "\<not> necessary choice"
    "powerNatural \<longrightarrow> (\<forall> a. necessary a)"
  shows "\<not> powerNatural"
  using assms by blast

lemma a_natural_power_of_will_can_be_necessary_to_humanity_while_its_election_of_a_means_is_contingent:
  fixes endAct meansAct :: "'a"
    and necessary enacted :: "'a \<Rightarrow> bool"
    and naturalPower :: "bool"
  assumes "naturalPower"
    "enacted endAct \<and> necessary endAct"
    "enacted meansAct \<and> \<not> necessary meansAct"
  shows "(naturalPower \<and> enacted endAct \<and> enacted meansAct) \<and> endAct \<noteq> meansAct \<and> \<not> (\<forall> a. enacted a \<longrightarrow> necessary a)"
  using assms by blast

lemma the_personal_determination_of_how_one_wills_yields_one_will_only_if_it_fixes_the_identity_of_the_natural_power:
  fixes christ :: "'p"
    and divine human :: "'w"
    and exercisedBy :: "'w \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "exercisedBy divine christ \<and> exercisedBy human christ"
    "\<forall> w v p. exercisedBy w p \<longrightarrow> exercisedBy v p \<longrightarrow> w = v"
  shows "divine = human"
  using assms by blast

lemma the_personal_mode_of_human_willing_can_be_conformity_to_the_divine_without_identity_of_its_natural_power:
  fixes human divine :: "'w"
    and humanNature divineNature :: "'n"
    and natureOf :: "'w \<Rightarrow> 'n"
    and conforms :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "natureOf human = humanNature \<and> natureOf divine = divineNature"
    "humanNature \<noteq> divineNature"
    "conforms human divine"
  shows "conforms human divine \<and> human \<noteq> divine"
  using assms by metis

lemma the_prayer_in_luke_contrasts_a_temporal_human_will_with_eternal_divine_willing_on_ambroses_interpretation:
  fixes mine yours :: "'w"
    and human divine temporal :: "'w \<Rightarrow> bool"
  assumes "human mine \<and> divine yours"
    "\<forall> w. human w \<longrightarrow> temporal w"
    "\<forall> w. divine w \<longrightarrow> \<not> temporal w"
  shows "(human mine \<and> divine yours) \<and> mine \<noteq> yours"
  using assms by blast

lemma restricting_the_proper_name_of_will_to_reason_excludes_a_sensory_will_if_no_participative_use_is_admitted:
  fixes sensory :: "'f"
    and sensitive rational will :: "'f \<Rightarrow> bool"
  assumes "sensitive sensory"
    "\<forall> f. sensitive f \<longrightarrow> \<not> rational f"
    "\<forall> f. will f \<longrightarrow> rational f"
  shows "\<not> will sensory"
  using assms by blast

lemma excluding_the_serpents_poison_excludes_sensitive_appetite_only_if_the_type_covers_the_whole_faculty:
  fixes christ :: "'p"
    and appetite poisoned :: "'p \<Rightarrow> bool"
  assumes "\<not> poisoned christ"
    "\<forall> p. appetite p \<longrightarrow> poisoned p"
  shows "\<not> appetite christ"
  using assms by blast

lemma the_serpents_poison_can_figure_corruption_while_sensual_appetite_itself_remains:
  fixes christ :: "'p"
    and appetite disordered hasPoison :: "'p \<Rightarrow> bool"
  assumes "appetite christ"
    "\<not> disordered christ"
    "\<forall> p. hasPoison p \<longrightarrow> disordered p"
  shows "(appetite christ \<and> \<not> hasPoison christ) \<and> \<not> (\<forall> p. appetite p \<longrightarrow> hasPoison p)"
  using assms by blast

lemma one_human_nature_excludes_a_second_proper_human_will_if_natural_powers_are_counted_one_per_nature_here:
  fixes reason sense :: "'f"
    and human :: "'n"
    and natureOf :: "'f \<Rightarrow> 'n"
    and proper :: "'f \<Rightarrow> bool"
  assumes "natureOf reason = human \<and> natureOf sense = human"
    "proper reason"
    "reason \<noteq> sense"
    "\<forall> f g. proper f \<longrightarrow> proper g \<longrightarrow> natureOf f = natureOf g \<longrightarrow> f = g"
  shows "\<not> proper sense"
  using assms by metis

lemma the_visibility_of_a_surface_through_color_illustrates_why_participation_need_not_add_a_second_independent_principle:
  fixes sense reason :: "'f"
    and follows :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and denominatedBy :: "'f \<Rightarrow> 'f"
    and properPrinciple :: "'f \<Rightarrow> 'f"
    and distinctFaculty :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "follows sense reason"
    "\<forall> f r. follows f r \<longrightarrow> denominatedBy f = properPrinciple r"
    "distinctFaculty sense reason"
  shows "(distinctFaculty sense reason \<and> denominatedBy sense = properPrinciple reason) \<and> \<not> (\<forall> f r. distinctFaculty f r \<longrightarrow> denominatedBy f \<noteq> properPrinciple r)"
  using assms by blast

lemma ambroses_association_of_assumed_sorrow_and_will_supports_a_sensory_application_of_will:
  fixes sorrow :: "'a"
    and sensitive ascribedToWill :: "'a \<Rightarrow> bool"
  assumes "ascribedToWill sorrow"
    "sensitive sorrow"
  shows "(\<exists> a. sensitive a \<and> ascribedToWill a) \<and> \<not> (\<forall> a. sensitive a \<longrightarrow> \<not> ascribedToWill a)"
  using assms by blast

lemma damascenes_two_kinds_of_human_willing_yield_two_powers_only_if_each_kind_of_act_has_a_separate_power:
  fixes natural rational :: "'a"
    and power :: "'a \<Rightarrow> 'f"
  assumes "natural \<noteq> rational"
    "\<forall> a b. a \<noteq> b \<longrightarrow> power a \<noteq> power b"
  shows "power natural \<noteq> power rational"
  using assms by blast

lemma the_analogy_with_intellect_and_reason_yields_distinct_appetitive_powers_only_if_the_compared_cognitive_powers_are_distinct:
  fixes intellect reasoning :: "'f"
    and appetite :: "'f \<Rightarrow> 'f"
  assumes "intellect \<noteq> reasoning"
    "\<forall> a b. a \<noteq> b \<longrightarrow> appetite a \<noteq> appetite b"
  shows "appetite intellect \<noteq> appetite reasoning"
  using assms by blast

lemma one_intellective_power_for_simple_apprehension_and_reasoning_removes_the_premise_of_the_appetite_analogy:
  fixes intellect reasoning :: "'f"
    and appetite :: "'f \<Rightarrow> 'a"
  assumes "intellect = reasoning"
  shows "appetite intellect = appetite reasoning"
  using assms by blast

lemma calling_pity_a_rational_will_yields_an_extra_will_only_if_pity_requires_a_distinct_power:
  fixes pity nature :: "'w"
    and rational :: "'w \<Rightarrow> bool"
  assumes "rational pity \<and> rational nature"
    "pity \<noteq> nature"
  shows "\<exists> a b. rational a \<and> rational b \<and> a \<noteq> b"
  using assms by blast

lemma pitys_recoil_from_anothers_harm_absolutely_considered_can_be_an_act_of_the_natural_will:
  fixes pity :: "'a"
    and natureWill :: "'f"
    and recoilsAtOtherHarm :: "'a \<Rightarrow> bool"
    and bears :: "'a \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "recoilsAtOtherHarm pity"
    "\<forall> a. recoilsAtOtherHarm a \<longrightarrow> bears a natureWill"
  shows "\<exists> a. recoilsAtOtherHarm a \<and> bears a natureWill"
  using assms by blast

lemma first_motion_in_a_single_order_of_human_acts_fixes_one_proper_rational_will:
  fixes a b :: "'f"
    and rationalWill firstMover :: "'f \<Rightarrow> bool"
  assumes "rationalWill a \<and> rationalWill b"
    "\<forall> f. rationalWill f \<longrightarrow> firstMover f"
    "\<forall> f g. firstMover f \<longrightarrow> firstMover g \<longrightarrow> f = g"
  shows "a = b"
  using assms by blast

end
