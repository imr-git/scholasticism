theory Aquinas_TheGradesOfLifeAndTheUnityOfTheAnimal
  imports Aquinas_ManyThinkersAndTheOneNatureThatTheyUnderstand
begin

lemma opposed_verdicts_about_corruptibility_distinguish_two_principles_if_both_verdicts_are_applied_to_the_principles_in_this_human:
  fixes sensing thinking :: "'kind"
    and corruptible :: "'kind \<Rightarrow> bool"
  assumes "corruptible sensing"
    "\<not> corruptible thinking"
  shows "sensing \<noteq> thinking \<and> (\<exists> x y. corruptible x \<and> \<not> corruptible y)"
  using assms by metis

lemma moving_the_corruptibility_of_two_forms_to_the_genera_of_the_animated_wholes_would_split_the_genus_animal:
  fixes human horse :: "'person"
    and soul genus :: "'person \<Rightarrow> 'kind"
    and mortal :: "'kind \<Rightarrow> bool"
  assumes "\<not> mortal (soul human) \<and> mortal (soul horse)"
    "genus human = genus horse"
    "\<forall> x y. genus x = genus y \<longrightarrow> (mortal (soul x) \<longleftrightarrow> mortal (soul y))"
  shows "False"
  using assms by blast

lemma developmental_priority_would_require_two_simultaneous_souls_only_if_the_earlier_sensitive_principle_were_retained_alongside_the_later_intellectual_one:
  fixes earlier later :: "'kind"
    and sensitive intellectual :: "'person"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intellective :: "'person \<Rightarrow> bool"
  assumes "present sensitive earlier \<and> \<not> intellective sensitive"
    "present intellectual later \<and> intellective intellectual"
    "present sensitive later"
  shows "(sensitive \<noteq> intellectual \<and> present sensitive earlier) \<and> present sensitive later \<and> present intellectual later"
  using assms by metis

lemma a_logical_genus_and_difference_would_require_two_substantial_principles_if_every_such_pair_were_matters_and_forms_in_the_thing:
  fixes animal rational :: "'kind"
    and supplies :: "'kind \<Rightarrow> 'kind"
    and logicallyPrior realSubstrate :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "logicallyPrior animal rational"
    "\<forall> x y. logicallyPrior x y \<longrightarrow> realSubstrate (supplies x) (supplies y)"
    "\<forall> x y. realSubstrate x y \<longrightarrow> x \<noteq> y"
  shows "realSubstrate (supplies animal) (supplies rational) \<and> supplies animal \<noteq> supplies rational"
  using assms by blast

lemma gennadiuss_one_soul_performs_the_two_offices_assigned_to_two_principles_in_the_position_he_reports:
  fixes soul :: "'kind"
    and animates governs chooses :: "'kind \<Rightarrow> bool"
  assumes "animates soul \<and> governs soul"
    "\<forall> x. governs x \<longrightarrow> chooses x"
  shows "(animates soul \<and> governs soul \<and> chooses soul) \<and> \<not> (\<forall> x y. animates x \<longrightarrow> governs y \<longrightarrow> x \<noteq> y)"
  using assms by blast

lemma a_thoracic_spirited_power_and_bodily_craving_are_located_differently_in_the_timaeus:
  fixes spirited craving :: "'person"
    and chest lower :: "'kind"
    and located :: "'person \<Rightarrow> 'kind"
    and associatedWithLiver :: "'person \<Rightarrow> bool"
  assumes "located spirited = chest"
    "located craving = lower \<and> associatedWithLiver craving"
    "chest \<noteq> lower"
  shows "(spirited \<noteq> craving \<and> located craving \<noteq> chest) \<and> associatedWithLiver craving"
  using assms by metis

lemma the_survival_of_sensation_and_appetite_in_each_divided_part_refutes_an_exclusive_bodily_location_for_either_operation:
  fixes left right :: "'kind"
    and senses desires :: "'kind \<Rightarrow> bool"
  assumes "left \<noteq> right"
    "senses left \<and> senses right"
    "\<forall> p. senses p \<longrightarrow> desires p"
  shows "(senses left \<and> desires left \<and> senses right \<and> desires right) \<and> \<not> (\<forall> p. senses p \<longrightarrow> p = left)"
  using assms by metis

lemma two_movers_can_move_one_body_even_where_two_principles_of_substantial_unity_cannot_be_assigned_to_it:
  fixes body :: "'person"
    and first second :: "'kind"
    and moves constitutes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "moves first body \<and> moves second body"
    "first \<noteq> second"
    "\<forall> f g p. constitutes f p \<longrightarrow> constitutes g p \<longrightarrow> f = g"
  shows "(moves first body \<and> moves second body) \<and> \<not> (constitutes first body \<and> constitutes second body)"
  using assms by blast

lemma animal_in_the_definition_of_human_rules_out_both_an_accidental_pairing_and_the_reverse_order_of_essential_predication:
  fixes human animal :: "'kind"
    and inDefinition :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and accidental separate :: "bool"
  assumes "inDefinition animal human \<and> \<not> inDefinition human animal"
    "\<not> accidental"
    "separate \<longrightarrow> accidental \<or> inDefinition human animal"
  shows "\<not> separate \<and> (inDefinition animal human \<and> \<not> inDefinition human animal)"
  using assms by blast

lemma interference_between_intense_operations_supports_one_subject_only_if_independent_principles_cannot_interfere_in_that_way:
  fixes first second :: "'kind"
    and subject :: "'kind \<Rightarrow> 'person"
    and impedes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "impedes first second"
    "\<forall> x y. subject x \<noteq> subject y \<longrightarrow> \<not> impedes x y"
  shows "subject first = subject second \<and> \<not> (\<forall> x y. impedes x y \<longrightarrow> subject x \<noteq> subject y)"
  using assms by blast

lemma the_intellectual_souls_ability_to_supply_both_subordinate_grades_of_operation_transfers_through_the_sensitive_grade:
  fixes mind sense growth :: "'person"
    and exercises :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and containsPower :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "containsPower mind sense"
    "containsPower sense growth"
    "\<forall> x y f. containsPower x y \<longrightarrow> exercises y f \<longrightarrow> exercises x f"
  shows "(\<forall> f. exercises sense f \<longrightarrow> exercises mind f) \<and> (\<forall> f. exercises growth f \<longrightarrow> exercises mind f)"
  using one_intellective_soul_suffices_for_lower_vital_powers[where intellective=mind and sensitive=sense and nutritive=growth and exercises=exercises and includesPower=containsPower, OF assms] .

lemma being_sensitive_alone_and_being_sensitive_with_intellect_have_different_implications_for_the_souls_natural_continuance:
  fixes brute human :: "'kind"
    and sensitive thinks mortal :: "'kind \<Rightarrow> bool"
  assumes "sensitive brute \<and> sensitive human"
    "\<not> thinks brute \<and> thinks human"
    "\<forall> x. sensitive x \<longrightarrow> \<not> thinks x \<longrightarrow> mortal x"
    "\<forall> x. thinks x \<longrightarrow> \<not> mortal x"
  shows "(mortal brute \<and> \<not> mortal human) \<and> \<not> (\<forall> x. sensitive x \<longrightarrow> mortal x) \<and> \<not> (\<forall> x. sensitive x \<longrightarrow> \<not> mortal x)"
  using assms by blast

lemma a_difference_in_mortality_of_forms_leaves_both_animated_composites_mortal_members_of_one_animal_genus:
  fixes human horse :: "'person"
    and genus soul :: "'person \<Rightarrow> 'kind"
    and mortal :: "'person \<Rightarrow> bool"
    and soulPerishes :: "'kind \<Rightarrow> bool"
  assumes "genus human = genus horse"
    "mortal human \<and> mortal horse"
    "\<not> soulPerishes (soul human) \<and> soulPerishes (soul horse)"
  shows "(genus human = genus horse \<and> mortal human \<and> mortal horse) \<and> \<not> (\<forall> x y. genus x = genus y \<longrightarrow> (soulPerishes (soul x) \<longleftrightarrow> soulPerishes (soul y)))"
  using assms by blast

lemma successive_sensitive_and_intellectual_principles_do_not_imply_two_concurrent_souls_in_the_mature_human:
  fixes early later :: "'kind"
    and sensitive intellective :: "'person"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and senses thinks :: "'person \<Rightarrow> bool"
  assumes "present sensitive early \<and> \<not> thinks sensitive"
    "\<not> present sensitive later \<and> present intellective later"
    "senses intellective \<and> thinks intellective"
  shows "(early \<noteq> later \<and> sensitive \<noteq> intellective) \<and> (senses intellective \<and> thinks intellective) \<and> \<not> (present sensitive later \<and> present intellective later)"
  using assms by metis

lemma the_generic_and_specific_accounts_can_be_separated_in_definition_while_one_source_supplies_both_powers:
  fixes soul :: "'person"
    and sensing thinking :: "'kind"
    and supplies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and inGenus :: "'kind \<Rightarrow> bool"
  assumes "supplies soul sensing \<and> supplies soul thinking"
    "inGenus sensing \<and> \<not> inGenus thinking"
  shows "(sensing \<noteq> thinking \<and> supplies soul sensing \<and> supplies soul thinking) \<and> \<not> (\<forall> p x y. supplies p x \<longrightarrow> supplies p y \<longrightarrow> x = y)"
  using assms by blast

end
