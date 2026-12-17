theory The_Acts_Of_Penance_Their_Signs_And_Their_Object
  imports Lombard_Forgiven_Sins_And_Anointing_Arguments Aquinas_TertiaPenanceAndVirtue The_Stage_Of_An_Interruption_And_The_Object_Of_Memory
begin

lemma requiring_an_externally_supplied_thing_for_every_sacrament_would_exclude_the_penitential_rite:
  fixes penance :: "'r"
    and sacrament bodilyCover suppliedThing :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. sacrament r \<longrightarrow> bodilyCover r"
    "\<forall> r. bodilyCover r \<longrightarrow> suppliedThing r"
    "\<not> suppliedThing penance"
  shows "\<not> sacrament penance"
  using assms by blast

lemma exercises_and_external_medicines_show_two_ways_a_sensible_reality_can_enter_a_healing:
  fixes exercise plaster :: "'a"
    and actOfPatient suppliedSubstance sensible therapeutic :: "'a \<Rightarrow> bool"
  assumes "actOfPatient exercise \<and> \<not> suppliedSubstance exercise"
    "suppliedSubstance plaster \<and> therapeutic plaster"
    "\<forall> a. actOfPatient a \<longrightarrow> sensible a"
    "\<forall> a. actOfPatient a \<longrightarrow> therapeutic a"
  shows "(sensible exercise \<and> therapeutic exercise \<and> therapeutic plaster) \<and> \<not> (\<forall> a. sensible a \<and> therapeutic a \<longrightarrow> suppliedSubstance a)"
  using assms by blast

lemma the_interior_origin_of_repentance_conflicts_with_a_ministerial_requirement_only_under_an_exclusive_account_of_its_origin:
  fixes penance :: "'r"
    and inspired suppliedByMinisters sacrament :: "'r \<Rightarrow> bool"
  assumes "inspired penance"
    "\<forall> r. inspired r \<longrightarrow> \<not> suppliedByMinisters r"
    "\<forall> r. sacrament r \<longrightarrow> suppliedByMinisters r"
  shows "\<not> sacrament penance"
  using assms by blast

lemma the_agent_of_the_interior_inspiration_and_the_minister_who_completes_the_rite_answer_different_questions:
  fixes penitent priest :: "'a"
    and movedByGod furnishesActs absolves completes givesMatter :: "'a \<Rightarrow> bool"
  assumes "movedByGod penitent"
    "\<forall> a. movedByGod a \<longrightarrow> furnishesActs a"
    "absolves priest"
    "\<forall> a. absolves a \<longrightarrow> completes a"
    "\<not> givesMatter priest"
  shows "(furnishesActs penitent \<and> completes priest) \<and> \<not> (\<forall> a. completes a \<longrightarrow> givesMatter a)"
  using assms by blast

lemma the_absence_of_a_middle_term_would_break_the_threefold_pattern_alleged_of_the_sacraments:
  fixes penance :: "'r"
    and sacrament :: "'r \<Rightarrow> bool"
    and belongs :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
    and signified signifies :: "'a \<Rightarrow> bool"
  assumes "\<forall> r. sacrament r \<longrightarrow> (\<exists> x. belongs x r \<and> signified x \<and> signifies x)"
    "\<not> (\<exists> x. belongs x penance \<and> signified x \<and> signifies x)"
  shows "\<not> sacrament penance"
  using assms by blast

lemma the_interior_penitence_signified_by_the_whole_outward_rite_can_itself_signify_remission_and_concur_in_its_causation:
  fixes outer inner pardon :: "'a"
    and signifies causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and jointlyCause :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "signifies outer inner"
    "signifies inner pardon"
    "inner \<noteq> pardon"
    "causes outer inner"
    "\<forall> x y. causes x y \<longrightarrow> signifies y pardon \<longrightarrow> jointlyCause x y pardon"
  shows "((\<exists> y. signifies outer y \<and> signifies y pardon) \<and> inner \<noteq> pardon) \<and> jointlyCause outer inner pardon"
proof -
  have h: "(\<exists>y. signifies outer y \<and> signifies y pardon) \<and> inner \<noteq> pardon"
    by (rule an_intermediate_reality_can_be_both_signified_and_a_sign_in_the_reported_account_of_penance[where external=outer and internal=inner and pardon=pardon and signifies=signifies, OF assms(1-3)])
  from h assms(2,4,5) show ?thesis by blast
qed

lemma peters_command_to_simon_supplies_the_penitential_case_for_the_analogy_with_baptismal_cleansing:
  fixes baptism penance :: "'r"
    and prescribedForFault purifies sacramental :: "'r \<Rightarrow> bool"
  assumes "sacramental baptism \<and> purifies baptism"
    "prescribedForFault penance"
    "\<forall> r. prescribedForFault r \<longrightarrow> purifies r"
    "\<forall> r. sacramental baptism \<longrightarrow> purifies baptism \<longrightarrow> purifies r \<longrightarrow> prescribedForFault r \<longrightarrow> sacramental r"
  shows "sacramental penance"
  using assms by blast

lemma the_public_acts_of_confession_and_absolution_meet_the_test_of_sacred_signification_in_one_celebration:
  fixes confession absolution :: "'e"
    and conversion forgiveness :: "'f"
    and rite :: "'r"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sacramental :: "'r \<Rightarrow> bool"
  assumes "signifies confession conversion"
    "signifies absolution forgiveness"
    "conversion \<noteq> forgiveness"
    "(\<exists> x y. signifies confession x \<and> signifies absolution y \<and> x \<noteq> y) \<longrightarrow> sacramental rite"
  shows "sacramental rite"
proof -
  have h: "\<exists>x y. signifies confession x \<and> signifies absolution y \<and> x \<noteq> y"
    by (rule the_acts_of_the_penitent_and_the_minister_express_two_distinct_sacred_realities[where confession=confession and absolution=absolution and conversion=conversion and forgiveness=forgiveness and signifies=signifies, OF assms(1-3)])
  from h assms(4) show ?thesis by blast
qed

lemma the_impossibility_of_sanctifying_fault_excludes_it_from_a_kind_of_matter_that_must_be_sanctified:
  fixes fault :: "'x"
    and material sanctifiable opposesGrace :: "'x \<Rightarrow> bool"
  assumes "opposesGrace fault"
    "\<forall> x. opposesGrace x \<longrightarrow> \<not> sanctifiable x"
    "\<forall> x. material x \<longrightarrow> sanctifiable x"
  shows "\<not> material fault"
  using assms by blast

lemma the_exclusion_of_fault_from_consecrable_matter_leaves_it_available_as_the_object_of_a_penitential_act:
  fixes fault sorrow :: "'x"
    and proximate sanctifiable remote :: "'x \<Rightarrow> bool"
    and directedAt :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "\<forall> x. proximate x \<longrightarrow> sanctifiable x"
    "\<not> sanctifiable fault"
    "proximate sorrow"
    "directedAt sorrow fault"
    "\<forall> x y. proximate x \<longrightarrow> directedAt x y \<longrightarrow> remote y"
  shows "(remote fault \<and> \<not> proximate fault) \<and> \<not> (\<forall> x. remote x \<longrightarrow> sanctifiable x)"
  using assms by blast

lemma taking_every_feature_of_the_old_life_as_a_ground_for_repentance_would_include_the_penalties_of_mortal_life:
  fixes penalty :: "'x"
    and oldLife fault objectOfPenance :: "'x \<Rightarrow> bool"
  assumes "oldLife penalty"
    "\<not> fault penalty"
    "\<forall> x. oldLife x \<longrightarrow> objectOfPenance x"
  shows "objectOfPenance penalty \<and> \<not> (\<forall> x. objectOfPenance x \<longrightarrow> fault x)"
  using assms by blast

lemma old_life_can_be_an_object_under_the_respect_of_fault_without_mere_suffering_becoming_a_fault:
  fixes guilty afflicted :: "'x"
    and oldLife attachedFault objectAsGuilty :: "'x \<Rightarrow> bool"
  assumes "oldLife guilty \<and> oldLife afflicted"
    "attachedFault guilty \<and> \<not> attachedFault afflicted"
    "\<forall> x. objectAsGuilty x \<longleftrightarrow> oldLife x \<and> attachedFault x"
  shows "(objectAsGuilty guilty \<and> \<not> objectAsGuilty afflicted) \<and> \<not> (\<forall> x. oldLife x \<longrightarrow> objectAsGuilty x)"
  using assms by blast

lemma the_existence_of_other_remedies_for_inherited_and_venial_fault_would_exclude_them_only_on_an_exclusivity_assumption:
  fixes inherited venial :: "'x"
    and otherRemedy underPenance :: "'x \<Rightarrow> bool"
  assumes "otherRemedy inherited \<and> otherRemedy venial"
    "\<forall> x. otherRemedy x \<longrightarrow> \<not> underPenance x"
  shows "\<not> underPenance inherited \<and> \<not> underPenance venial"
  using assms by blast

lemma voluntary_commission_and_the_principal_end_of_the_rite_distinguish_mortal_venial_and_original_fault:
  fixes mortal venial inherited :: "'x"
    and chosen principal proper :: "'x \<Rightarrow> bool"
  assumes "chosen mortal \<and> chosen venial"
    "\<not> chosen inherited"
    "principal mortal \<and> \<not> principal venial \<and> \<not> principal inherited"
    "\<forall> x. proper x \<longleftrightarrow> chosen x"
  shows "(proper mortal \<and> principal mortal) \<and> (proper venial \<and> \<not> principal venial) \<and> (\<not> proper inherited \<and> \<not> principal inherited)"
  using assms by blast

lemma pauls_rebuke_identifies_the_deed_as_the_object_of_the_repentance_that_was_lacking:
  fixes person :: "'p"
    and deed :: "'a"
    and did repentedOf owesRepentance :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and culpable :: "'a \<Rightarrow> bool"
  assumes "did person deed \<and> culpable deed"
    "\<not> repentedOf person deed"
    "\<forall> p a. did p a \<longrightarrow> culpable a \<longrightarrow> owesRepentance p a"
  shows "(owesRepentance person deed \<and> \<not> repentedOf person deed) \<and> \<not> (\<forall> p a. owesRepentance p a \<longrightarrow> repentedOf p a)"
  using assms by blast

lemma the_fault_can_be_remote_matter_precisely_because_it_is_to_be_destroyed_by_the_acts_used_as_proximate_matter:
  fixes fault sorrow :: "'x"
    and directedAgainst :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and employed toBeUndone toBeCommitted :: "'x \<Rightarrow> bool"
  assumes "employed sorrow"
    "directedAgainst sorrow fault"
    "toBeUndone fault"
    "\<forall> x. toBeUndone x \<longrightarrow> \<not> toBeCommitted x"
  shows "(\<exists> x y. employed x \<and> directedAgainst x y \<and> toBeUndone y) \<and> \<not> toBeCommitted fault"
proof -
  have h: "\<exists>x y. employed x \<and> directedAgainst x y \<and> toBeUndone y"
    by (rule the_sin_toward_which_penance_is_directed_is_distinct_from_the_act_employed_as_its_matter[where fault=fault and detestation=sorrow and directedAgainst=directedAgainst and employsAsMatter=employed and toBeUndone=toBeUndone, OF assms(1-3)])
  from h assms(3,4) show ?thesis by blast
qed

end
