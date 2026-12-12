theory Lombard_Creation_And_Image
  imports Lombard_Angelic_Creation
begin

lemma isaiahs_seraph_tests_the_rule_for_external_mission:
  fixes messenger :: "'angel"
    and high sent :: "'angel \<Rightarrow> bool"
  assumes mission: "sent messenger"
    and rankReading: "high messenger"
  shows "\<not> (\<forall>a. high a \<longrightarrow> \<not> sent a)"
  using assms by metis

lemma number_of_people_exceeds_individual_guardian_slots:
  fixes people elect guardians :: "nat"
  assumes numberOfAngels: "guardians = elect"
    and humanPopulation: "elect < people"
  shows "\<not> (people \<le> guardians)"
  using assms by linarith

lemma absence_of_light_allows_a_created_dark_medium:
  fixes air :: "'medium"
    and created lit dark :: "'medium \<Rightarrow> bool"
  assumes material: "created air"
    and beforeLight: "\<not> lit air"
    and privation: "\<forall>m. dark m \<longleftrightarrow> \<not> lit m"
  shows "\<exists>m. created m \<and> dark m \<and> \<not> lit m"
  using assms by metis

lemma the_creative_word_is_not_a_successive_sound:
  fixes word light :: "'reality"
    and audibleSequence mutable newlyFormed :: "'reality \<Rightarrow> bool"
  assumes unchanging: "\<not> mutable word"
    and voice: "\<forall>x. audibleSequence x \<longrightarrow> mutable x"
    and effect: "newlyFormed light"
    and formation: "\<forall>x. newlyFormed x \<longrightarrow> mutable x"
  shows "\<not> audibleSequence word \<and> word \<noteq> light"
  using assms by metis

lemma second_day_refutes_goodness_only_if_expressly_named:
  fixes second :: "'day"
    and divineWork good explicitVerdict :: "'day \<Rightarrow> bool"
  assumes firmament: "divineWork second"
    and goodness: "\<forall>d. divineWork d \<longrightarrow> good d"
    and silence: "\<not> explicitVerdict second"
  shows "good second \<and> \<not> (\<forall>d. good d \<longrightarrow> explicitVerdict d)"
  using assms by metis

lemma the_first_days_precede_their_stellar_markers:
  fixes firstDay :: "'day"
    and elapsed markedByLuminaries :: "'day \<Rightarrow> bool"
  assumes triad: "elapsed firstDay"
    and beforeFourth: "\<not> markedByLuminaries firstDay"
  shows "\<not> (\<forall>d. elapsed d \<longrightarrow> markedByLuminaries d)"
  using assms by metis

lemma sabbath_rest_coexists_with_the_governance_of_creation:
  fixes governance :: "'work"
    and occursOnSabbath establishesKind :: "'work \<Rightarrow> bool"
  assumes continues: "occursOnSabbath governance"
    and cessation: "\<forall>a. occursOnSabbath a \<longrightarrow> \<not> establishesKind a"
  shows "(\<exists>a. occursOnSabbath a \<and> \<not> establishesKind a) \<and> \<not> (\<forall>a. \<not> occursOnSabbath a)"
  using assms by metis

lemma created_image_does_not_entail_equality_with_exemplar:
  fixes human son :: "'subject"
    and image equalToExemplar begotten :: "'subject \<Rightarrow> bool"
  assumes humanImage: "image human"
    and finiteLikeness: "\<not> equalToExemplar human"
    and naturalBirth: "begotten son"
    and equality: "\<forall>x. begotten x \<longrightarrow> equalToExemplar x"
  shows "equalToExemplar son \<and> \<not> (\<forall>x. image x \<longrightarrow> equalToExemplar x)"
  using assms by metis

lemma mutable_soul_cannot_be_a_share_of_immutable_deity:
  fixes soul :: "'being"
    and divinePortion mutable :: "'being \<Rightarrow> bool"
  assumes changing: "mutable soul"
    and immutable: "\<forall>x. divinePortion x \<longrightarrow> \<not> mutable x"
  shows "\<not> divinePortion soul"
  using assms by metis

lemma tree_named_by_transgression_can_be_naturally_good:
  fixes tree :: "'thing"
    and created good occasion :: "'thing \<Rightarrow> bool"
  assumes garden: "created tree"
    and works: "\<forall>x. created x \<longrightarrow> good x"
    and disobedience: "occasion tree"
  shows "\<exists>x. occasion x \<and> good x"
  using assms by metis

lemma prior_material_is_not_a_seminal_cause_of_every_form:
  fixes formation :: "'effect"
    and priorMaterial seminal ordinary :: "'effect \<Rightarrow> bool"
  assumes rib: "priorMaterial formation"
    and special: "\<not> seminal formation"
    and naturalCourse: "\<forall>x. ordinary x \<longrightarrow> seminal x"
  shows "priorMaterial formation \<and> \<not> ordinary formation"
  using assms by metis

lemma original_and_resurrection_immortality_have_different_strength:
  fixes adamic risen dies :: "'course \<Rightarrow> bool"
  assumes survival: "\<exists>c. adamic c \<and> \<not> dies c"
    and mortality: "\<exists>c. adamic c \<and> dies c"
    and incorruptible: "\<forall>c. risen c \<longrightarrow> \<not> dies c"
  shows "(\<exists>c. adamic c \<and> \<not> dies c) \<and> \<not> (\<forall>c. adamic c \<longrightarrow> \<not> dies c) \<and> \<not> (\<exists>c. risen c \<and> dies c)"
  using assms by metis

end
