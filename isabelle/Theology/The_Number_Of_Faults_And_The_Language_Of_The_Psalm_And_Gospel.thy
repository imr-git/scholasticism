theory The_Number_Of_Faults_And_The_Language_Of_The_Psalm_And_Gospel
  imports Fullness_In_An_Office_And_The_Witness_Of_The_Precursors Lombard_Growth_And_Temptation_Arguments Lombard_Oath_Obligation_And_Grace_Arguments Scriptural_Witnesses_To_The_First_Advent Equal_Loss_Of_Justice_And_Unequal_Strength_Of_Desire
begin

lemma loss_of_a_restraint_can_make_an_act_possible_without_producing_that_act_on_every_occasion:
  fixes quiet active :: "'s"
    and restrained movement possible :: "'s \<Rightarrow> bool"
  assumes "\<not> restrained quiet \<and> \<not> restrained active"
    "\<not> movement quiet \<and> movement active"
    "\<forall> s. \<not> restrained s \<longrightarrow> possible s"
    "\<forall> s. restrained s \<longrightarrow> \<not> movement s"
  shows "(possible quiet \<and> \<not> movement quiet) \<and> (possible active \<and> movement active) \<and> (\<forall> s. movement s \<longrightarrow> \<not> restrained s) \<and> \<not> (\<forall> s. possible s \<longrightarrow> movement s)"
  using assms by blast

lemma the_psalmists_statement_in_the_person_of_humanity_applies_to_an_infant_without_attributing_davids_deeds_to_the_infant:
  fixes david infant :: "'p"
    and sharesOrigin inherits prone committedPersonal :: "'p \<Rightarrow> bool"
  assumes "sharesOrigin david \<and> sharesOrigin infant"
    "\<forall> p. sharesOrigin p \<longrightarrow> inherits p"
    "\<forall> p. inherits p \<longrightarrow> prone p"
    "committedPersonal david \<and> \<not> committedPersonal infant"
  shows "(inherits david \<and> inherits infant) \<and> (prone infant \<and> \<not> committedPersonal infant) \<and> \<not> (\<forall> p. inherits p \<longrightarrow> committedPersonal p)"
  using assms by blast

lemma jeromes_several_seekers_and_the_trope_for_herod_alone_satisfy_different_readings_of_the_same_matthean_plural:
  fixes herod council :: "'p"
    and literal trope :: "'r"
    and plural :: "'r \<Rightarrow> bool"
    and designates :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "herod \<noteq> council"
    "plural literal \<and> plural trope"
    "designates literal herod \<and> designates literal council"
    "\<forall> p. designates trope p \<longleftrightarrow> p = herod"
  shows "(\<exists> x y. designates literal x \<and> designates literal y \<and> x \<noteq> y) \<and> (designates trope herod \<and> \<not> designates trope council) \<and> \<not> (\<forall> r. plural r \<longrightarrow> (\<exists> x y. designates r x \<and> designates r y \<and> x \<noteq> y))"
  using assms by metis

lemma several_inducements_attaching_to_one_eating_and_actual_disobedience_supply_distinct_explanations_of_plural_description:
  fixes eating :: "'a"
    and food rank knowledge :: "'o"
    and proposed :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and gluttonous vainglorious excessiveAcquisition avaricious monetary :: "'o \<Rightarrow> bool"
    and violates disobedient :: "'a \<Rightarrow> bool"
  assumes "proposed eating food \<and> proposed eating rank \<and> proposed eating knowledge"
    "gluttonous food"
    "vainglorious rank"
    "excessiveAcquisition knowledge"
    "\<forall> item. excessiveAcquisition item \<longrightarrow> avaricious item"
    "\<not> monetary knowledge"
    "violates eating"
    "\<forall> a. violates a \<longrightarrow> disobedient a"
  shows "disobedient eating \<and> (\<exists> x. proposed eating x \<and> gluttonous x) \<and> (\<exists> x. proposed eating x \<and> vainglorious x) \<and> (\<exists> x. proposed eating x \<and> avaricious x \<and> \<not> monetary x)"
proof -
  note h = the_three_inducements_at_genesis_do_not_require_three_outward_acts_or_a_monetary_object_for_avarice[where eating=eating and food=food and rank=rank and knowledge=knowledge and proposed=proposed and gluttonous=gluttonous and vainglorious=vainglorious and excessiveAcquisition=excessiveAcquisition and avaricious=avaricious and monetary=monetary, OF assms(1-6)]
  from h assms(7,8) show ?thesis by blast
qed

lemma the_gloss_that_names_original_sin_and_the_reading_of_the_whole_kind_of_sin_allow_a_remedy_wider_than_the_fault_common_to_every_person:
  fixes inherited personal :: "'f"
    and agent other :: "'p"
    and reaches :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and sufficient :: "'f \<Rightarrow> bool"
    and moreExtensive :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and sharedDegree particularDegree :: "nat"
    and namesCommon :: "'f \<Rightarrow> bool"
  assumes "\<forall> x. reaches inherited x"
    "\<forall> x. reaches personal x \<longrightarrow> x = agent"
    "other \<noteq> agent"
    "sharedDegree < particularDegree"
    "sufficient inherited \<and> sufficient personal"
    "\<forall> x y. (\<forall> u. reaches y u \<longrightarrow> reaches x u) \<longrightarrow> (\<exists> u. reaches x u \<and> \<not> reaches y u) \<longrightarrow> moreExtensive x y"
    "namesCommon inherited"
  shows "(namesCommon inherited \<and> moreExtensive inherited personal) \<and> (sufficient personal \<and> personal \<noteq> inherited) \<and> \<not> (\<forall> f. sufficient f \<longrightarrow> f = inherited)"
proof -
  note h = a_worldwide_remedy_can_include_personal_faults_even_when_the_common_fault_has_priority[where inherited=inherited and personal=personal and agent=agent and other=other and reaches=reaches and sufficient=sufficient and moreExtensive=moreExtensive and sharedDegree=sharedDegree and particularDegree=particularDegree, OF assms(1-6)]
  from h assms(5,7) show ?thesis by blast
qed

lemma a_prohibition_can_disclose_what_is_wrong_and_occasion_its_increase_without_teaching_the_wrong_it_discloses:
  fixes hearer :: "'p"
    and coveting :: "'c"
    and bound fulfills violates :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and grace :: "'p \<Rightarrow> bool"
    and good moral ceremonial discloses teachesWrong occasion :: "'c \<Rightarrow> bool"
  assumes "good coveting"
    "bound hearer coveting"
    "\<not> grace hearer"
    "\<forall> p. fulfills p coveting \<longrightarrow> grace p"
    "\<forall> p. bound p coveting \<longrightarrow> \<not> fulfills p coveting \<longrightarrow> violates p coveting"
    "moral coveting"
    "\<forall> c. moral c \<longrightarrow> \<not> ceremonial c"
    "\<forall> c. good c \<longrightarrow> discloses c \<and> \<not> teachesWrong c"
    "occasion coveting"
  shows "(discloses coveting \<and> violates hearer coveting) \<and> (occasion coveting \<and> \<not> teachesWrong coveting) \<and> \<not> (\<forall> c. occasion c \<longrightarrow> teachesWrong c)"
proof -
  note h = the_law_against_coveting_is_a_moral_instance_of_the_killing_letter_even_without_a_ceremonial_command[where hearer=hearer and coveting=coveting and bound=bound and fulfills=fulfills and violates=violates and grace=grace and good=good and moral=moral and ceremonial=ceremonial, OF assms(1-7)]
  from h assms(8,9) show ?thesis by blast
qed

lemma a_later_parent_cannot_subtract_additional_justice_from_a_child_whose_original_endowment_is_already_entirely_wanting:
  fixes due :: "'gift \<Rightarrow> bool"
    and before after :: "'gift \<Rightarrow> bool"
    and witness :: "'gift"
  assumes "due witness"
    "\<forall> x. due x \<longrightarrow> \<not> before x"
    "\<forall> x. after x \<longrightarrow> before x"
  shows "(\<forall> x. due x \<longrightarrow> \<not> after x) \<and> \<not> (\<exists> x. due x \<and> before x \<and> \<not> after x) \<and> (due witness \<and> \<not> before witness \<and> \<not> after witness)"
  using assms by blast

lemma a_prenatal_remedy_makes_being_conceived_in_the_condition_and_being_delivered_in_the_condition_distinct_propositions:
  fixes jeremiah john david :: "'p"
    and expresslySanctified promisedSpirit prenatalGrace conceivedIn deliveredIn :: "'p \<Rightarrow> bool"
  assumes "expresslySanctified jeremiah"
    "promisedSpirit john"
    "\<forall> p. expresslySanctified p \<longrightarrow> prenatalGrace p"
    "\<forall> p. promisedSpirit p \<longrightarrow> prenatalGrace p"
    "conceivedIn jeremiah"
    "\<forall> p. prenatalGrace p \<longrightarrow> \<not> deliveredIn p"
    "deliveredIn david"
  shows "(conceivedIn jeremiah \<and> \<not> deliveredIn jeremiah) \<and> (prenatalGrace john \<and> deliveredIn david) \<and> \<not> (\<forall> p. conceivedIn p \<longrightarrow> deliveredIn p)"
proof -
  note h = the_prophecies_distinguish_jeremiahs_express_sanctification_and_johns_promised_fullness_of_the_spirit[where jeremiah=jeremiah and john=john and expresslySanctified=expresslySanctified and promisedSpirit=promisedSpirit and prenatalGrace=prenatalGrace, OF assms(1-4)]
  from h assms(5-7) show ?thesis by blast
qed

end
