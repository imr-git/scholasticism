theory What_An_Angel_Knows_Through_Its_Own_Form
  imports Moral_Habit_Subjects Aquinas_AngelicEnd Aquinas_AngelicKnowledge
begin

lemma the_exclusion_of_material_inherence_leaves_a_created_intellect_capable_of_reception:
  fixes immaterial pureAct beyondNature canReceive materialInherence :: "'p \<Rightarrow> bool"
  assumes spirit: "immaterial angel" and unique: "\<forall>x. pureAct x \<longrightarrow> x = god" and creature: "angel \<noteq> god"
    and elevated: "beyondNature angel" and reception: "\<forall>x. \<not> pureAct x \<longrightarrow> beyondNature x \<longrightarrow> canReceive x"
    and excluded: "\<forall>x. immaterial x \<longrightarrow> \<not> materialInherence x"
  shows "\<not> materialInherence angel \<and> canReceive angel \<and> \<not> (\<forall>x. canReceive x \<longrightarrow> materialInherence x)"
proof -
  have both: "immaterial angel \<and> canReceive angel"
    by (rule Moral_Habit_Subjects.angelic_immateriality_does_not_imply_pure_act
        [where immaterial=immaterial and pureAct=pureAct and beyondNature=beyondNature and canReceive=canReceive and angel=angel and god=god, OF spirit unique creature elevated reception])
  show ?thesis using both excluded by blast
qed

lemma knowing_itself_by_its_own_form_does_not_make_that_form_the_sufficient_medium_for_every_object:
  fixes own :: "'e \<Rightarrow> 'f" and actual present through :: "'f \<Rightarrow> 'e \<Rightarrow> bool" and represents :: "'f \<Rightarrow> 'obj \<Rightarrow> bool"
  assumes intelligible: "actual (own angel) angel" and subsists: "present (own angel) angel"
    and knowledge: "\<forall>f x. actual f x \<longrightarrow> present f x \<longrightarrow> through f x" and given: "represents other item"
    and onlyByImpression: "\<forall>f. represents f item \<longrightarrow> f = other" and different: "other \<noteq> own angel"
  shows "through (own angel) angel \<and> represents other item \<and> \<not> (\<forall>obj. represents (own angel) obj)"
proof -
  have self: "through (own angel) angel"
    by (rule Aquinas_AngelicKnowledge.an_immaterial_subsistent_form_knows_itself
      [where angel=angel and ownForm=own and actuallyIntelligible=actual and presentIn=present and knowsThrough=through, OF intelligible subsists knowledge])
  show ?thesis using self given onlyByImpression different by metis
qed

lemma two_things_can_be_known_in_one_wider_form_without_the_form_being_unlimited:
  fixes rep :: "'f \<Rightarrow> 'e \<Rightarrow> bool" and narrower :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes covers: "narrower left broad \<and> narrower right broad" and known: "rep left a \<and> rep right b"
    and includeRep: "\<forall>n u x. narrower n u \<longrightarrow> rep n x \<longrightarrow> rep u x" and limit: "\<not> rep broad further"
  shows "rep broad a \<and> rep broad b \<and> \<not> (\<forall>x. rep broad x)"
proof -
  have both: "rep broad a \<and> rep broad b"
    by (rule Aquinas_AngelicKnowledge.a_more_universal_species_can_cover_multiple_objects
      [where narrower=narrower and represents=rep and narrowA=left and narrowB=right and broad=broad and a=a and b=b, OF covers known includeRep])
  show ?thesis using both limit by blast
qed

lemma an_intermediate_intellectual_actuality_is_neither_pure_potency_nor_full_actuality:
  "\<exists>human angel divine :: bool \<Rightarrow> bool. (\<forall>obj. \<not> human obj) \<and> angel True \<and> \<not> angel False \<and> (\<forall>obj. divine obj) \<and>
    \<not> (\<forall>obj. human obj \<longleftrightarrow> angel obj) \<and> \<not> (\<forall>obj. angel obj \<longleftrightarrow> divine obj)"
  by (rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>obj. obj"], rule exI[of _ "\<lambda>_. True"], auto)

lemma a_superior_created_rank_does_not_dispense_with_grace_for_attaining_the_supernatural_end:
  fixes highest turns natural grace :: "'e \<Rightarrow> bool"
  assumes rank: "highest angel" and turn: "turns angel" and sources: "\<forall>x. turns x \<longrightarrow> natural x \<or> grace x"
    and excess: "\<not> natural angel"
  shows "highest angel \<and> grace angel \<and> \<not> (\<forall>x. highest x \<longrightarrow> natural x)"
proof -
  have grace_from_conversion: "turns angel \<longrightarrow> grace angel"
    by (rule Aquinas_AngelicEnd.conversion_to_glory_requires_grace
      [where angel=angel and turnsToGlory=turns and naturallySufficient=natural and helpedByGrace=grace, OF sources excess])
  show ?thesis using rank turn grace_from_conversion excess by blast
qed

lemma an_undivided_essence_can_have_intellectual_and_voluntary_relations_to_distinct_objects:
  "\<exists>part :: unit \<Rightarrow> unit \<Rightarrow> bool. \<exists>knows wills :: unit \<Rightarrow> bool \<Rightarrow> bool.
    (\<forall>x. \<not> part x ()) \<and> knows () True \<and> knows () False \<and> wills () True \<and> wills () False \<and>
    \<not> ((\<exists>a b. knows () a \<and> knows () b \<and> a \<noteq> b) \<longrightarrow> (\<exists>x. part x ()))"
  by (rule exI[of _ "\<lambda>_ _. False"], rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ "\<lambda>_ _. True"], auto)

lemma receiving_and_imparting_wisdom_distinguishes_participation_from_identity_with_its_source:
  fixes receives :: "'e \<Rightarrow> 'e \<Rightarrow> bool" and likeness :: "'e \<Rightarrow> bool"
  assumes "receives cherub god" "receives lower cherub" "\<forall>x. \<not> receives x x"
    "\<forall>x. receives x god \<longrightarrow> likeness x"
  shows "likeness cherub \<and> cherub \<noteq> god \<and> lower \<noteq> cherub \<and> \<not> (\<forall>x. likeness x \<longrightarrow> x = god)"
  using assms by metis

lemma excluding_a_disposition_to_natural_bodily_being_does_not_exclude_a_disposition_to_operation:
  fixes received bodilyBeing operative :: "'h \<Rightarrow> bool"
  assumes "\<forall>h. bodilyBeing h \<longrightarrow> \<not> received h" "received illumination" "operative illumination"
  shows "(\<not> (\<exists>h. received h \<and> bodilyBeing h)) \<and> (\<exists>h. received h \<and> operative h \<and> \<not> bodilyBeing h)"
  using assms by blast

end
