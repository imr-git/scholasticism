theory Integrated_Categories
  imports Integrated_Change Integrated_Accidents AccidentsXLVI AccidentsXLVII AccidentsLIII
    AccidentsXL AccidentsXLI AccidentsXLII AccidentsXLIV AccidentsXLV AccidentsLI AccidentsLII AccidentsXLIII AccidentsXLVIII AccidentsL Substances39
begin

datatype orchard_body = Arbor | Pomum
datatype orchard_stage = Before_Fruit | Paired | Warmer | Moved | Turned
fun orchard_instant :: "orchard_stage \<Rightarrow> real" where
  "orchard_instant Before_Fruit = -1" | "orchard_instant Paired = 0" | "orchard_instant Warmer = 1"
| "orchard_instant Moved = 2" | "orchard_instant Turned = 3"
fun body_topic :: "orchard_body \<Rightarrow> world_topic" where "body_topic Arbor = Tree" | "body_topic Pomum = Fruit"
definition body_present :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> bool" where
  "body_present t b \<longleftrightarrow> exists_here (world_at_time (orchard_instant t)) (body_topic b)"

text \<open>XLII.3 and XLIII.3–5. Each heat belongs to its own body. The tree's
  generative faculty can remain when its productive exercise ceases.\<close>
datatype orchard_quality = Heat orchard_body | Generative_Faculty
fun quality_owner :: "orchard_quality \<Rightarrow> orchard_body" where
  "quality_owner (Heat b) = b" | "quality_owner Generative_Faculty = Arbor"
definition inheres_at :: "orchard_stage \<Rightarrow> orchard_quality \<Rightarrow> orchard_body \<Rightarrow> bool" where
  "inheres_at t q b \<longleftrightarrow> body_present t b \<and> quality_owner q = b"
definition generative_exercise :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> bool" where
  "generative_exercise t b \<longleftrightarrow> produces (world_at_time (orchard_instant t)) (body_topic b) Fruit"

theorem persisting_faculty_and_exercised_cause:
  "inheres_at Paired Generative_Faculty Arbor \<and> generative_exercise Paired Arbor \<and>
   proper_cause (world_at_time (orchard_instant Paired)) Tree Fruit \<and>
   inheres_at Warmer Generative_Faculty Arbor \<and> \<not> generative_exercise Warmer Arbor \<and>
   materially_supports sample_world Tree Size \<and> depends_on sample_world Size Tree"
proof -
  have inh: "is_borne_by sample_world Size Tree" by (simp add: sample_world_def)
  have support: "materially_supports sample_world Tree Size \<and> depends_on sample_world Size Tree"
    using sample_accidents.inhering_accident_and_subject[OF inh] by blast
  show ?thesis using support by (simp add: inheres_at_def body_present_def generative_exercise_def
    world_at_time_def proper_cause_def sample_world_def)
qed

text \<open>The numerical readings denote sampled degrees on a rational scale.
  They impose no indivisible least increment (XLVI.1 §§30–40 and XLVI.4).\<close>
fun heat_intensity :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> rat" where
  "heat_intensity t Arbor = 1"
| "heat_intensity Before_Fruit Pomum = 1" | "heat_intensity Paired Pomum = 1"
| "heat_intensity Warmer Pomum = 2" | "heat_intensity Moved Pomum = 2" | "heat_intensity Turned Pomum = 2"

definition realizes_degree :: "rat \<Rightarrow> orchard_stage \<Rightarrow> orchard_body \<Rightarrow> bool" where
  "realizes_degree d t b \<longleftrightarrow> inheres_at t (Heat b) b \<and> 0 < d \<and> d \<le> heat_intensity t b"
definition presupposes_degree :: "rat \<Rightarrow> rat \<Rightarrow> bool" where
  "presupposes_degree h l \<longleftrightarrow> (\<forall>t b. realizes_degree h t b \<longrightarrow> realizes_degree l t b) \<and>
     (\<exists>t b. realizes_degree l t b \<and> \<not> realizes_degree h t b)"
definition interchangeable_degrees :: "rat \<Rightarrow> rat \<Rightarrow> bool" where
  "interchangeable_degrees h l \<longleftrightarrow> (\<forall>t b. realizes_degree h t b \<longleftrightarrow> realizes_degree l t b)"

theorem intensification_retains_the_lower_degree:
  "realizes_degree 2 Warmer Pomum \<and> presupposes_degree 2 1 \<and> \<not> interchangeable_degrees 2 1"
proof -
  have retained: "\<And>t b. realizes_degree 2 t b \<Longrightarrow> realizes_degree 1 t b"
    unfolding realizes_degree_def by auto
  have first: "realizes_degree 1 Paired Pomum \<and> \<not> realizes_degree 2 Paired Pomum"
    by (simp add: realizes_degree_def inheres_at_def body_present_def world_at_time_def sample_world_def)
  have ordered: "presupposes_degree 2 1" unfolding presupposes_degree_def using first retained by blast
  have asym: "interchangeable_degrees 2 1 \<longrightarrow> \<not> presupposes_degree 2 1"
    unfolding interchangeable_degrees_def presupposes_degree_def by blast
  have degrees: "presupposes_degree 2 1 \<and> \<not> interchangeable_degrees 2 1"
    by (rule dm_46_1_ordered_degrees[where higherDegree="\<lambda>h l. l < h"])
       (use ordered asym in auto)
  then show ?thesis by (simp add: realizes_degree_def inheres_at_def body_present_def world_at_time_def sample_world_def)
qed

text \<open>XLII.7, XLVI.2 and XLVII.8,11. Equal heat requires both subjects
  actually to bear heat in the same degree.\<close>
definition equally_warm :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> orchard_body \<Rightarrow> bool" where
  "equally_warm t a b \<longleftrightarrow> inheres_at t (Heat a) a \<and> inheres_at t (Heat b) b \<and> a \<noteq> b \<and>
    heat_intensity t a = heat_intensity t b"
theorem relational_predication_varies_while_tree_heat_remains:
  "\<not> equally_warm Before_Fruit Arbor Pomum \<and> equally_warm Paired Arbor Pomum \<and>
   \<not> equally_warm Warmer Arbor Pomum \<and> heat_intensity Paired Arbor = heat_intensity Warmer Arbor \<and>
   inheres_at Warmer (Heat Arbor) Arbor \<and> inheres_at Warmer (Heat Pomum) Pomum"
proof -
  have absent: "inheres_at Before_Fruit (Heat Arbor) Arbor \<and> \<not> equally_warm Before_Fruit Arbor Pomum"
    by (rule dm_47_8_dependence_on_existing_term[where existsAsTerm="body_present Before_Fruit"
       and preserved="\<lambda>b. inheres_at Before_Fruit (Heat b) b" and actualReference="\<lambda>a b. body_present Before_Fruit a \<and> body_present Before_Fruit b"])
       (auto simp: equally_warm_def inheres_at_def body_present_def world_at_time_def sample_world_def)
  show ?thesis using absent by (simp add: equally_warm_def inheres_at_def body_present_def world_at_time_def sample_world_def)
qed

datatype orchard_kind = Qualitative_Heat | Generative_Power
fun quality_kind :: "orchard_quality \<Rightarrow> orchard_kind" where
  "quality_kind (Heat b) = Qualitative_Heat" | "quality_kind Generative_Faculty = Generative_Power"

definition common_species :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> orchard_body \<Rightarrow> bool" where
  "common_species t a b \<longleftrightarrow> (\<exists>q r. inheres_at t q a \<and> inheres_at t r b \<and> quality_kind q = quality_kind r)"
definition common_genus :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> orchard_body \<Rightarrow> bool" where
  "common_genus t a b \<longleftrightarrow> (\<exists>q r. inheres_at t q a \<and> inheres_at t r b)"

text \<open>XLVII.11 §§10–21. The specific likeness grounded by heat remains when
  degrees differ. Common genus leaves the degree open.\<close>
theorem specifically_alike_at_unequal_degrees:
  "common_species Warmer Arbor Pomum \<and> common_genus Warmer Arbor Pomum \<and> Arbor \<noteq> Pomum \<and> \<not> equally_warm Warmer Arbor Pomum"
proof -
  have warm: "inheres_at Warmer (Heat Arbor) Arbor \<and> inheres_at Warmer (Heat Pomum) Pomum"
    using relational_predication_varies_while_tree_heat_remains by blast
  have same: "common_species Warmer Arbor Pomum"
    unfolding common_species_def by (rule exI[where x="Heat Arbor"], rule exI[where x="Heat Pomum"], simp add: warm)
  have likeness: "common_species Warmer Arbor Pomum \<and> Arbor \<noteq> Pomum \<longrightarrow>
    common_genus Warmer Arbor Pomum \<and> (common_genus Warmer Arbor Pomum \<and> Arbor \<noteq> Pomum)"
    by (rule dm_47_11_generic_and_specific_likeness[where distinctSubjects="(\<noteq>)"
      and groundsLikeness="\<lambda>a b. common_genus Warmer a b \<and> a \<noteq> b"])
       (auto simp: common_species_def common_genus_def)
  show ?thesis using same likeness relational_predication_varies_while_tree_heat_remains by simp
qed

text \<open>XL.1, LI.1 §§14–21 and LII.1 §§7–11. In this one-dimensional geometry,
  translation shifts the occupied interval. Turning the fruit exchanges the
  positions of named tips while holding its occupied interval fixed.\<close>
fun body_center :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> int" where
  "body_center t Arbor = 0" | "body_center Before_Fruit Pomum = 4" | "body_center Paired Pomum = 4"
| "body_center Warmer Pomum = 4" | "body_center Moved Pomum = 8" | "body_center Turned Pomum = 8"
fun half_span :: "orchard_body \<Rightarrow> int" where "half_span Arbor = 2" | "half_span Pomum = 1"

definition named_tips :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> int \<times> int" where
  "named_tips t b = (let c = body_center t b; h = half_span b in
     if t = Turned \<and> b = Pomum then (c+h,c-h) else (c-h,c+h))"
definition occupied_at :: "orchard_stage \<Rightarrow> orchard_body \<Rightarrow> real \<Rightarrow> bool" where
  "occupied_at t b x \<longleftrightarrow> of_int (body_center t b - half_span b) \<le> x \<and> x \<le> of_int (body_center t b + half_span b)"

theorem translation_and_reorientation:
  "heat_intensity Warmer Pomum = heat_intensity Moved Pomum \<and> body_center Warmer Pomum \<noteq> body_center Moved Pomum \<and>
   (\<forall>x. occupied_at Warmer Pomum x \<longleftrightarrow> occupied_at Moved Pomum (x+4)) \<and>
   (\<forall>x. occupied_at Moved Pomum x \<longleftrightarrow> occupied_at Turned Pomum x) \<and> named_tips Moved Pomum \<noteq> named_tips Turned Pomum"
  by (auto simp: occupied_at_def named_tips_def)

text \<open>LIII.1 §§3–7 and LIII.2 §§2–5. The ribbon is an artificial ornament.
  Its placement leaves the tree's heat, extent, location and arrangement fixed.\<close>
datatype local_object = Body_Object orchard_body | Ribbon
fun ribbon_coordinate :: "orchard_stage \<Rightarrow> int" where
  "ribbon_coordinate Before_Fruit = 16" | "ribbon_coordinate Paired = 16" | "ribbon_coordinate Warmer = 16"
| "ribbon_coordinate Moved = 16" | "ribbon_coordinate Turned = 0"
definition worn_at :: "orchard_stage \<Rightarrow> local_object \<Rightarrow> local_object \<Rightarrow> bool" where
  "worn_at t wearer ornament \<longleftrightarrow> (\<exists>b. wearer = Body_Object b \<and> ornament = Ribbon \<and> body_present t b \<and> ribbon_coordinate t = body_center t b)"

fun intrinsic_profile :: "orchard_stage \<Rightarrow> local_object \<Rightarrow> rat \<times> int \<times> int \<times> (int \<times> int)" where
  "intrinsic_profile t (Body_Object b) = (heat_intensity t b, half_span b, body_center t b, named_tips t b)"
| "intrinsic_profile t Ribbon = (0,1,ribbon_coordinate t,(ribbon_coordinate t-1,ribbon_coordinate t+1))"

theorem extrinsic_adornment_of_tree:
  "\<not> worn_at Moved (Body_Object Arbor) Ribbon \<and> worn_at Turned (Body_Object Arbor) Ribbon \<and>
   intrinsic_profile Moved (Body_Object Arbor) = intrinsic_profile Turned (Body_Object Arbor) \<and>
   \<not> (\<forall>s t. intrinsic_profile s (Body_Object Arbor) = intrinsic_profile t (Body_Object Arbor) \<longrightarrow>
      (worn_at s (Body_Object Arbor) Ribbon \<longleftrightarrow> worn_at t (Body_Object Arbor) Ribbon))"
proof -
  let ?w = "Body_Object Arbor"
  have bare: "\<not> worn_at Moved ?w Ribbon" by (simp add: worn_at_def)
  have dressed: "worn_at Turned ?w Ribbon"
    by (simp add: worn_at_def body_present_def world_at_time_def sample_world_def)
  have fixed: "intrinsic_profile Moved ?w = intrinsic_profile Turned ?w" by (simp add: named_tips_def)
  have result: "worn_at Turned ?w Ribbon \<and> \<not> (\<forall>s t. intrinsic_profile s ?w = intrinsic_profile t ?w \<longrightarrow>
      (worn_at s ?w Ribbon \<longleftrightarrow> worn_at t ?w Ribbon))"
    by (rule dm_53_1_clothing_as_extrinsic_form[where
      newIntrinsicMode="\<lambda>w. intrinsic_profile Moved w \<noteq> intrinsic_profile Turned w"
      and properlyPlacedOn="\<lambda>a w. worn_at Turned w a" and clothedBy="worn_at Turned"
      and intrinsicModeRequired="\<lambda>w a. \<forall>s t. intrinsic_profile s w = intrinsic_profile t w \<longrightarrow> (worn_at s w a \<longleftrightarrow> worn_at t w a)"
      and wearer="?w" and cloak=Ribbon]) (use bare dressed fixed in blast)+
  show ?thesis using bare fixed result by blast
qed
text \<open>XL.6 §§1–2, 5–11 and XLI.4 §§4–6, 9–14. Each line length has the same
  dimensional species. Counting presently existing bodies gives one before
  generation and two at generation.\<close>
fun units_at :: "orchard_stage \<Rightarrow> orchard_body list" where
  "units_at Before_Fruit = [Arbor]" | "units_at Paired = [Arbor, Pomum]"
| "units_at Warmer = [Arbor, Pomum]" | "units_at Moved = [Arbor, Pomum]" | "units_at Turned = [Arbor, Pomum]"

lemma counted_iff_present: "b \<in> set (units_at s) \<longleftrightarrow> body_present s b"
  by (cases s; cases b; simp add: body_present_def world_at_time_def sample_world_def)

datatype spatial_measure = Endpoint | Orchard_Line nat | Orchard_Surface | Orchard_Solid | Count orchard_stage
fun measure_species :: "spatial_measure \<Rightarrow> nat + nat" where
  "measure_species Endpoint = Inl 0" | "measure_species (Orchard_Line n) = Inl 1"
| "measure_species Orchard_Surface = Inl 2" | "measure_species Orchard_Solid = Inl 3"
| "measure_species (Count s) = Inr (length (units_at s))"
fun measure_dimension :: "spatial_measure \<Rightarrow> nat" where
  "measure_dimension Endpoint = 0" | "measure_dimension (Orchard_Line n) = 1"
| "measure_dimension Orchard_Surface = 2" | "measure_dimension Orchard_Solid = 3" | "measure_dimension (Count s) = 0"

theorem dimension_and_count_diverge:
  "measure_dimension (Orchard_Line 1) = 1 \<and> measure_dimension Endpoint = 0 \<and>
   measure_species (Orchard_Line 1) = measure_species (Orchard_Line 3) \<and>
   measure_species (Orchard_Line 1) \<noteq> measure_species Orchard_Surface \<and> measure_species Orchard_Surface \<noteq> measure_species Orchard_Solid \<and>
   measure_species (Count Before_Fruit) \<noteq> measure_species (Count Paired)"
proof -
  let ?same = "\<lambda>a b. measure_species a = measure_species b"
  have invariant: "\<And>a b. ?same a b \<Longrightarrow> (2 \<le> measure_dimension a \<longleftrightarrow> 2 \<le> measure_dimension b) \<and>
      (3 \<le> measure_dimension a \<longleftrightarrow> 3 \<le> measure_dimension b)"
    by (case_tac a; case_tac b; simp_all)
  note dims = dm_40_6_dimensional_species[where line="Orchard_Line 1" and surface=Orchard_Surface and solid=Orchard_Solid
    and tip=Endpoint and sameSpecies="?same" and hasBreadth="\<lambda>a. 2 \<le> measure_dimension a" and hasDepth="\<lambda>a. 3 \<le> measure_dimension a"
    and extendedMagnitude="\<lambda>a. 0 < measure_dimension a" and continuousQuantity="\<lambda>a. 0 < measure_dimension a"]
  have all_dims: "(0 < measure_dimension (Orchard_Line 1) \<and> 0 < measure_dimension Orchard_Surface \<and>
      0 < measure_dimension Orchard_Solid \<and> \<not> 0 < measure_dimension Endpoint) \<and>
      \<not> ?same (Orchard_Line 1) Orchard_Surface \<and> \<not> ?same (Orchard_Line 1) Orchard_Solid \<and> \<not> ?same Orchard_Surface Orchard_Solid"
    by (rule dims) ((intro allI impI, rule invariant, assumption), simp_all)
  have distinct: "\<not> ?same (Orchard_Line 1) Orchard_Surface \<and> \<not> ?same Orchard_Surface Orchard_Solid"
    using all_dims by blast
  let ?lin = "\<lambda>a. \<exists>n. a = Orchard_Line n"
  let ?numbered = "\<lambda>a. \<exists>s. a = Count s"
  let ?different = "\<lambda>a b. \<exists>s t. a = Count s \<and> b = Count t \<and> length (units_at s) \<noteq> length (units_at t)"
  note coord = dm_41_4_coordination_of_quantities[where
    q="Orchard_Line 1" and a="Orchard_Line 1" and b="Orchard_Line 3" and c="Count Before_Fruit" and d="Count Paired"
    and quantity="\<lambda>a. 0 < measure_dimension a \<or> ?numbered a" and continuous="\<lambda>a. 0 < measure_dimension a" and discrete="?numbered"
    and line="?lin" and surface="\<lambda>a. a = Orchard_Surface" and body="\<lambda>a. a = Orchard_Solid"
    and determinedByUnitCount="\<lambda>a. \<exists>s. measure_species a = Inr (length (units_at s))"
    and differentLengthsOnly="\<lambda>a b. ?lin a \<and> ?lin b \<and> a \<noteq> b" and sameDimension="\<lambda>a b. measure_dimension a = 1 \<and> measure_dimension b = 1"
    and sameContinuousSpecies="?same" and differentUnitCounts="?different" and sameNumericSpecies="?same"]
  have count_kind: "(((0 < measure_dimension (Orchard_Line 1) \<or> ?numbered (Orchard_Line 1)) \<longrightarrow>
       (?lin (Orchard_Line 1) \<or> Orchard_Line 1 = Orchard_Surface \<or> Orchard_Line 1 = Orchard_Solid) \<or>
         (\<exists>s. measure_species (Orchard_Line 1) = Inr (length (units_at s)))) \<and>
      ((?lin (Orchard_Line 1) \<and> ?lin (Orchard_Line 3) \<and> Orchard_Line 1 \<noteq> Orchard_Line 3 \<longrightarrow> ?same (Orchard_Line 1) (Orchard_Line 3)) \<and>
       (?different (Count Before_Fruit) (Count Paired) \<longrightarrow> \<not> ?same (Count Before_Fruit) (Count Paired))))"
    by (rule coord) simp_all
  have criterion: "?different (Count Before_Fruit) (Count Paired)" by simp
  have unequal_lines: "?lin (Orchard_Line 1) \<and> ?lin (Orchard_Line 3) \<and> Orchard_Line 1 \<noteq> Orchard_Line 3" by simp
  have same_line: "?same (Orchard_Line 1) (Orchard_Line 3) \<and> \<not> ?same (Count Before_Fruit) (Count Paired)"
    using count_kind[THEN conjunct2] criterion unequal_lines by blast
  show ?thesis using distinct same_line by simp
qed

text \<open>XLIV.10 §§9–17. A rational observer repeats the same act of counting
  two objects. In the illustrative learning law, ease improves up to the
  fixed source strength. Suárez calls this kind of growth probable.\<close>
definition counting_readiness :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "counting_readiness k n = min n k"

theorem equal_counting_practice:
  assumes unsaturated: "n < k"
  shows "length (units_at Paired) = length (units_at Warmer) \<and>
    counting_readiness k n < counting_readiness k (n+1) \<and> \<not> k < counting_readiness k (n+1)"
proof -
  let ?act = "\<lambda>i::nat. k"
  have improvement: "(?act n = ?act (n+1) \<and> n < k) \<longrightarrow>
    counting_readiness k n < counting_readiness k (n+1) \<and> \<not> k < counting_readiness k (n+1)"
    by (rule dm_44_10_two_senses_of_growth[where equalPractice="\<lambda>i. ?act i = ?act (i+1)"
       and belowSaturation="\<lambda>i. i < k" and strongerSource="\<lambda>i. ?act i < ?act (i+1)"
       and easierAtSameDegree="\<lambda>i. counting_readiness k i < counting_readiness k (i+1)"
       and readinessAboveSource="\<lambda>i. k < counting_readiness k (i+1)"])
       (auto simp: counting_readiness_def)
  show ?thesis using improvement unsaturated by simp
qed

text \<open>XLV.2 §§4–10, 14–20 and XLV.4 §§3–8, 13–16. A natural mixture can
  admit heat and cold at imperfect degrees. Absence of heat is a privative
  extreme. The degree bound is specific to this illustration.\<close>
datatype thermal_extreme = Hot_Form | Cold_Form | Heat_Absent
definition positive_pair :: "thermal_extreme \<Rightarrow> thermal_extreme \<Rightarrow> bool" where
  "positive_pair a b \<longleftrightarrow> a \<noteq> Heat_Absent \<and> b \<noteq> Heat_Absent"
definition extremes_apart :: "thermal_extreme \<Rightarrow> thermal_extreme \<Rightarrow> bool" where
  "extremes_apart a b \<longleftrightarrow> (a = Hot_Form \<and> b = Cold_Form) \<or> (a = Cold_Form \<and> b = Hot_Form)"
fun degree_at :: "thermal_extreme \<Rightarrow> rat \<Rightarrow> rat \<Rightarrow> rat" where
  "degree_at Hot_Form h c = h" | "degree_at Cold_Form h c = c" | "degree_at Heat_Absent h c = 0"
definition excludes_full :: "thermal_extreme \<Rightarrow> thermal_extreme \<Rightarrow> bool" where
  "excludes_full a b \<longleftrightarrow> (\<forall>h c. 0 \<le> h \<longrightarrow> 0 \<le> c \<longrightarrow> h+c \<le> 2 \<longrightarrow> \<not> (degree_at a h c = 2 \<and> degree_at b h c = 2))"
definition strictly_contrary :: "thermal_extreme \<Rightarrow> thermal_extreme \<Rightarrow> bool" where
  "strictly_contrary a b \<longleftrightarrow> positive_pair a b \<and> extremes_apart a b \<and> excludes_full a b"

theorem contrariety_and_privative_absence:
  "strictly_contrary Hot_Form Cold_Form \<and> \<not> strictly_contrary Hot_Form Heat_Absent \<and>
   (\<exists>h c::rat. 0<h \<and> 0<c \<and> h+c \<le> 2 \<and> h = heat_intensity Paired Pomum)"
proof -
  have exclusion: "excludes_full Hot_Form Cold_Form" by (auto simp: excludes_full_def)
  have criterion: "((\<not> excludes_full Hot_Form Heat_Absent \<and> \<not> extremes_apart Hot_Form Heat_Absent) \<or> Heat_Absent = Heat_Absent)
      \<longrightarrow> \<not> strictly_contrary Hot_Form Heat_Absent"
    by (rule dm_45_2_strict_contrariety[where positiveExtremes=positive_pair and maximallyDistant=extremes_apart
      and mutuallyExpel=excludes_full and mereCorrelatives="\<lambda>a b. \<not> excludes_full a b \<and> \<not> extremes_apart a b"
      and privativePair="\<lambda>a b. b = Heat_Absent"]) (simp_all add: strictly_contrary_def positive_pair_def)
  have mixture: "\<exists>h c::rat. 0<h \<and> 0<c \<and> h+c \<le> 2 \<and> h = heat_intensity Paired Pomum"
    by (rule exI[where x=1], rule exI[where x=1], simp)
  show ?thesis using criterion exclusion mixture by (simp add: strictly_contrary_def positive_pair_def extremes_apart_def)
qed

text \<open>XXXIX.1 §§8–9, 17–19 and XLII.1 §§4–8. Two settled, intrinsic,
  absolute determinations of the very same tree occupy different highest genera.\<close>
datatype accident_classification = Tree_Warmth | Tree_Size | Genus_Quality | Genus_Quantity
definition intrinsic_reading :: "accident_classification \<Rightarrow> bool" where
  "intrinsic_reading a \<longleftrightarrow> (a = Tree_Warmth \<and> inheres_at Paired (Heat Arbor) Arbor) \<or>
    (a = Tree_Size \<and> is_borne_by sample_world Size Tree)"
definition in_highest :: "accident_classification \<Rightarrow> accident_classification \<Rightarrow> bool" where
  "in_highest a k \<longleftrightarrow> intrinsic_reading a \<and> ((a = Tree_Warmth \<and> k = Genus_Quality) \<or> (a = Tree_Size \<and> k = Genus_Quantity))"

theorem intrinsic_predication_does_not_determine_genus:
  "\<not> (\<forall>a b k l. (intrinsic_reading a \<and> intrinsic_reading b) \<longrightarrow> in_highest a k \<longrightarrow> in_highest b l \<longrightarrow> k = l)"
proof -
  have heat: "intrinsic_reading Tree_Warmth" by (simp add: intrinsic_reading_def inheres_at_def body_present_def world_at_time_def sample_world_def)
  have size: "intrinsic_reading Tree_Size" by (simp add: intrinsic_reading_def sample_world_def)
  let ?abs = "\<lambda>a. a = Tree_Warmth \<or> a = Tree_Size"
  note qual = dm_42_1_absolute_perfection[where q=Tree_Warmth and quality="\<lambda>a. in_highest a Genus_Quality"
      and intrinsicSettledAccident=intrinsic_reading and absolute="?abs" and quantitative="\<lambda>a. a = Tree_Size"
      and positiveQuietPerfection="\<lambda>a. intrinsic_reading a \<and> ?abs a" and mereReference="\<lambda>a. \<not> ?abs a"
      and mereTransition="\<lambda>a. \<not> intrinsic_reading a"]
  have classified: "in_highest Tree_Warmth Genus_Quality" using qual heat unfolding in_highest_def by simp
  show ?thesis by (rule categorical_immediacy_with_crosscutting_divisions[where
    a=Tree_Warmth and b=Tree_Size and k=Genus_Quality and l=Genus_Quantity and OnSameSideOfDivision="\<lambda>a b. intrinsic_reading a \<and> intrinsic_reading b"])
    (use classified heat size in \<open>auto simp: in_highest_def\<close>)
qed

text \<open>LI.1 §§14–21, LII.1 §§7–11 and LIII.1 §§3–7. Translation, turning
  and placing an ornament give three different changes of predication using
  the same bodies, instants and coordinates.\<close>
definition same_place :: "orchard_body \<Rightarrow> orchard_stage \<Rightarrow> orchard_stage \<Rightarrow> bool" where
  "same_place b s t \<longleftrightarrow> (\<forall>x. occupied_at s b x \<longleftrightarrow> occupied_at t b x)"
definition same_order :: "orchard_body \<Rightarrow> orchard_stage \<Rightarrow> orchard_stage \<Rightarrow> bool" where
  "same_order b s t \<longleftrightarrow> named_tips s b = named_tips t b"
definition same_extent :: "orchard_body \<Rightarrow> orchard_stage \<Rightarrow> orchard_stage \<Rightarrow> bool" where
  "same_extent b s t \<longleftrightarrow> (\<forall>x. occupied_at s b x \<longleftrightarrow> occupied_at t b (x + of_int (body_center t b - body_center s b)))"

theorem location_posture_and_adornment:
  "(same_extent Pomum Warmer Moved \<and> \<not> same_place Pomum Warmer Moved) \<and>
   (same_place Pomum Moved Turned \<and> \<not> same_order Pomum Moved Turned) \<and>
   (intrinsic_profile Moved (Body_Object Arbor) = intrinsic_profile Turned (Body_Object Arbor) \<and>
      \<not> worn_at Moved (Body_Object Arbor) Ribbon \<and> worn_at Turned (Body_Object Arbor) Ribbon) \<and>
   \<not> (\<forall>s t. same_extent Pomum s t \<longrightarrow> same_place Pomum s t) \<and> \<not> (\<forall>s t. same_place Pomum s t \<longrightarrow> same_order Pomum s t)"
proof -
  have ext: "same_extent Pomum Warmer Moved" using translation_and_reorientation unfolding same_extent_def by simp
  have moved: "\<not> same_place Pomum Warmer Moved" unfolding same_place_def
    by (rule notI, drule spec[where x=4], simp add: occupied_at_def)
  have turn: "same_place Pomum Moved Turned \<and> \<not> same_order Pomum Moved Turned"
    using translation_and_reorientation unfolding same_place_def same_order_def by blast
  let ?place = "\<lambda>b. \<forall>s t. same_extent b s t \<longrightarrow> same_place b s t"
  let ?enclosed = "\<lambda>b. \<exists>c. c \<noteq> b \<and> (\<forall>x. occupied_at Moved b x \<longrightarrow> occupied_at Moved c x)"
  have presence: "\<not> ?place Pomum \<and> (body_present Moved Pomum \<and> \<not> ?enclosed Pomum \<longrightarrow> body_present Moved Pomum \<and> \<not> ?enclosed Pomum)"
    by (rule dm_51_1_intrinsic_local_presence[where unchangedQuantity="\<lambda>b. same_extent b Warmer Moved"
      and changedPresence="\<lambda>b. \<not> same_place b Warmer Moved" and presenceIdenticalToQuantity="?place"
      and unenclosedOuterBody="\<lambda>b. body_present Moved b \<and> \<not> ?enclosed b" and locallyPresent="body_present Moved"
      and externallyEnclosed="?enclosed" and body=Pomum and b=Pomum]) (use ext moved in blast)+
  let ?fix = "\<lambda>p::orchard_stage. \<forall>s t. same_place Pomum s t \<longrightarrow> same_order Pomum s t"
  let ?site = "\<lambda>s. body_present s Pomum"
  let ?ends = "\<lambda>s. fst (named_tips s Pomum) \<noteq> snd (named_tips s Pomum)"
  note sit = dm_52_1_position_and_presence[where body=Moved and before=Moved and after=Turned and p=Turned
    and wholePlaceSuffices="?fix" and postureOfPart="\<lambda>s. ?site s \<and> ?ends s" and localModeOfPart="?site"
    and partsOrderedAsWhole="\<lambda>s. ?site s \<and> ?ends s" and postureAccount="?ends" and partsMerelyLocated="?site" and localPresenceAccount="?site"
    and sameWholePlace="\<lambda>z a b. same_place Pomum a b" and rearrangedParts="\<lambda>z a b. \<not> same_order Pomum a b"
    and changedPosture="\<lambda>z a b. \<not> same_order Pomum a b"]
  have posture: "\<not> same_order Pomum Moved Turned \<and> \<not> ?fix Moved" using sit turn by blast
  show ?thesis using ext moved turn presence posture extrinsic_adornment_of_tree by blast
qed
text \<open>XLIII.3 §§2–6. The substance's form is a remote principle of the act.
  Heat that assists incidentally lacks the primary office of generating.\<close>
datatype orchard_principle = Substantial_Form | Generative_Principle | Auxiliary_Heat
definition operative_quality :: "orchard_principle \<Rightarrow> bool" where
  "operative_quality x \<longleftrightarrow> (x = Generative_Principle \<and> inheres_at Paired Generative_Faculty Arbor) \<or>
    (x = Auxiliary_Heat \<and> inheres_at Paired (Heat Arbor) Arbor)"
definition generating_power :: "orchard_principle \<Rightarrow> bool" where
  "generating_power x \<longleftrightarrow> operative_quality x \<and> x \<noteq> Substantial_Form \<and> x = Generative_Principle"

theorem proximate_power_and_incidental_heat:
  "generating_power Generative_Principle \<and> \<not> generating_power Substantial_Form \<and> \<not> generating_power Auxiliary_Heat \<and>
    generative_exercise Paired Arbor \<and> \<not> generative_exercise Warmer Arbor"
proof -
  have criterion: "\<And>p. (p = Substantial_Form \<or> p = Auxiliary_Heat) \<longrightarrow> \<not> generating_power p"
    by (rule dm_43_3_proximate_operative_principle[where quality=operative_quality and proximate="\<lambda>p. p \<noteq> Substantial_Form"
      and orderedPrimarilyToOperation="\<lambda>p. p = Generative_Principle" and remoteOnly="\<lambda>p. p = Substantial_Form"
      and onlyIncidentallyActs="\<lambda>p. p = Auxiliary_Heat"]) (simp_all add: generating_power_def)
  have primary: "generating_power Generative_Principle" using persisting_faculty_and_exercised_cause
    unfolding generating_power_def operative_quality_def by simp
  show ?thesis using primary criterion[of Substantial_Form] criterion[of Auxiliary_Heat]
    persisting_faculty_and_exercised_cause by blast
qed

text \<open>XLVIII.1 §§14–20. Production requires its source whenever exercised.
  L.2 §§10–16. The produced fruit exists at its first instant and perseveres
  subsequently, including after the tree's productive action ceases.\<close>
datatype causal_reading = Entity_Reading world_topic | Exercise_Reading exercise
fun obtains_at :: "real \<Rightarrow> causal_reading \<Rightarrow> bool" where
  "obtains_at t (Entity_Reading x) \<longleftrightarrow> exists_here (world_at_time t) x"
| "obtains_at t (Exercise_Reading e) \<longleftrightarrow> occurs e t"
fun from_at :: "real \<Rightarrow> causal_reading \<Rightarrow> world_topic \<Rightarrow> bool" where
  "from_at t (Entity_Reading x) s \<longleftrightarrow> depends_on (world_at_time t) x s"
| "from_at t (Exercise_Reading e) s \<longleftrightarrow> proceeds_from e s"

theorem action_requires_generator_while_term_endures:
  "Exercise_Reading Generate_Fruit \<noteq> Entity_Reading Fruit \<and>
   (\<forall>t. obtains_at t (Exercise_Reading Generate_Fruit) \<longrightarrow> from_at t (Exercise_Reading Generate_Fruit) Tree) \<and>
   (obtains_at 0 (Entity_Reading Fruit) \<and> \<not> perseveres Fruit 0) \<and>
   (obtains_at 1 (Entity_Reading Fruit) \<and> perseveres Fruit 1 \<and> \<not> from_at 1 (Entity_Reading Fruit) Tree)"
proof -
  let ?needs = "\<lambda>a. \<forall>t. obtains_at t a \<longrightarrow> from_at t a Tree"
  let ?indep = "\<lambda>a. \<exists>t. obtains_at t a \<and> \<not> from_at t a Tree"
  have dep: "?needs (Exercise_Reading Generate_Fruit)" by (simp add: proceeds_from_def)
  have later: "obtains_at 1 (Entity_Reading Fruit) \<and> \<not> from_at 1 (Entity_Reading Fruit) Tree"
    by (simp add: world_at_time_def sample_world_def)
  have criterion: "(Exercise_Reading Generate_Fruit = Exercise_Reading Generate_Fruit \<and> ?indep (Entity_Reading Fruit))
    \<longrightarrow> Exercise_Reading Generate_Fruit \<noteq> Entity_Reading Fruit"
    by (rule dm_48_1_action_as_dependence[where c="Entity_Reading Tree" and actionOf="\<lambda>a s. a = Exercise_Reading Generate_Fruit"
      and flowsFrom="\<lambda>a s. a = Exercise_Reading Generate_Fruit \<and> ?needs a" and intrinsicallyRefers="\<lambda>a s. ?needs a"
      and independentOfSource="\<lambda>a s. ?indep a"]) (use dep in blast)+
  have distinct: "Exercise_Reading Generate_Fruit \<noteq> Entity_Reading Fruit" using criterion later by blast
  let ?prior = "\<lambda>t. \<exists>u<t. obtains_at u (Entity_Reading Fruit)"
  have initial: "obtains_at 0 (Entity_Reading Fruit) \<and> \<not> ?prior 0" by (auto simp: world_at_time_def sample_world_def)
  have continued: "perseveres Fruit 0 \<longrightarrow> ?prior 0" unfolding perseveres_def
    by (metis less_imp_le order_refl obtains_at.simps(1))
  have first: "(0 = (0::real) \<longrightarrow> obtains_at 0 (Entity_Reading Fruit) \<and> \<not> perseveres Fruit 0) \<and>
     ((0::real) < 0 \<longrightarrow> obtains_at 0 (Entity_Reading Fruit) \<and> ?prior 0)"
    apply (rule dm_50_2_perseverance_in_existence[where initialInstant="\<lambda>t. t = 0" and existsAt="\<lambda>t. obtains_at t (Entity_Reading Fruit)"
       and priorContinuance="?prior" and strictDurationAt="perseveres Fruit" and continuesFromEarlier="\<lambda>t. 0 < t"])
    subgoal using initial by blast
    subgoal by (rule continued)
    subgoal by simp
    done
  show ?thesis using distinct dep first later fruit_perseveres_iff[of 1] by simp
qed

end
