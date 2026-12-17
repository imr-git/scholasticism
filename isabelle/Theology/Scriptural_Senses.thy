theory Scriptural_Senses
  imports Sacred_Doctrine
begin

lemma prophetic_speech_supplies_an_instance_of_metaphorical_teaching:
  assumes "\<exists>w. prophetic w \<and> by_likeness w" "\<And>w. by_likeness w \<Longrightarrow> metaphor w" "\<And>w. prophetic w \<Longrightarrow> sacred w"
  shows "\<exists>w. sacred w \<and> metaphor w" using assms by blast

lemma one_figure_can_serve_two_distinct_ends:
  assumes "uses poetry figure" "uses doctrine figure" "purpose poetry figure = delight"
    "purpose doctrine figure = instruction" "delight \<noteq> instruction"
  shows "(\<exists>f. uses poetry f \<and> uses doctrine f) \<and> purpose poetry figure \<noteq> purpose doctrine figure"
  using assms by metis

lemma a_beginner_can_be_taught_through_an_apt_image:
  assumes images: "\<And>t. spiritual t \<Longrightarrow> \<exists>i. sensible i \<and> represents i t"
    and learning: "\<And>i t. sensible i \<Longrightarrow> represents i t \<Longrightarrow> apt i t"
    and accessible: "\<And>i t. apt i t \<Longrightarrow> teaches_beginner i t"
  shows "\<forall>t. spiritual t \<longrightarrow> (\<exists>i. represents i t \<and> teaches_beginner i t)"
proof -
  have fit: "\<forall>t. spiritual t \<longrightarrow> (\<exists>i. represents i t \<and> apt i t)"
    by (rule teaching_by_sensible_likeness[where sensible=sensible]) (use images learning in auto)
  from fit accessible show ?thesis by blast
qed

lemma local_obscurity_is_compatible_with_open_instruction_elsewhere:
  assumes "veiled w t" "\<And>p x. veiled p x \<Longrightarrow> \<exists>q. clear_at q x" "\<not> clear_at w t"
  shows "\<exists>q. q \<noteq> w \<and> clear_at q t" using assms by metis

lemma the_lowly_image_can_better_mark_divine_transcendence:
  fixes rank :: "'i \<Rightarrow> nat"
  assumes "rank low < rank noble" "blocks_error low" "marks_distance low" "veils low"
    "\<And>i. blocks_error i \<Longrightarrow> marks_distance i \<Longrightarrow> veils i \<Longrightarrow> apt i"
  shows "apt low \<and> \<not> (\<forall>i. apt i \<longrightarrow> rank noble \<le> rank i)" using assms by (meson not_le)

lemma two_spiritual_readings_can_share_one_literal_event:
  assumes history: "literal_reading w event" and unique_event: "\<And>x. literal_reading w x \<Longrightarrow> x = event"
    and one: "figures event p" and two: "figures event q" and distinct: "p \<noteq> q"
  shows "(\<exists>x. literal_reading w x \<and> x = event) \<and>
    (\<exists>a b. a \<noteq> b \<and> spiritual_sense literal_reading figures w a \<and> spiritual_sense literal_reading figures w b)"
proof -
  have a: "spiritual_sense literal_reading figures w p" unfolding spiritual_sense_def using history one by blast
  have b: "spiritual_sense literal_reading figures w q" unfolding spiritual_sense_def using history two by blast
  from spiritual_sense_requires_literal[OF a] obtain x where "literal_reading w x" by blast
  with unique_event a b distinct show ?thesis by blast
qed

datatype spiritual_use = OldToNew | ChristToConduct | NewToGlory
datatype scriptural_reading = History | Allegory | Moral | Anagogy
datatype literal_task = Report | GiveCause | Reconcile
datatype hugh_reading = Historical | Allegorical | Tropological

fun use_as_reading where
  "use_as_reading OldToNew = Allegory" | "use_as_reading ChristToConduct = Moral"
  | "use_as_reading NewToGlory = Anagogy"

definition augustinian_allegory where "augustinian_allegory r \<longleftrightarrow> r \<noteq> History"
definition augustinian_literal :: "literal_task \<Rightarrow> scriptural_reading" where "augustinian_literal t = History"

fun hugh where
  "hugh History = Historical" | "hugh Moral = Tropological"
  | "hugh Allegory = Allegorical" | "hugh Anagogy = Allegorical"

lemma the_three_spiritual_uses_explain_the_two_shorter_classifications:
  "(\<forall>u. augustinian_allegory (use_as_reading u)) \<and> (\<forall>t. augustinian_literal t = History) \<and>
    hugh (use_as_reading OldToNew) = hugh (use_as_reading NewToGlory) \<and>
    hugh (use_as_reading ChristToConduct) \<noteq> hugh (use_as_reading NewToGlory)"
proof -
  have "augustinian_allegory (use_as_reading u)" for u
    by (cases u) (simp_all add: augustinian_allegory_def)
  then show ?thesis by (simp add: augustinian_literal_def)
qed

lemma several_intended_readings_can_belong_to_one_letter:
  assumes "p \<noteq> q" "intends w p" "intends w q" "\<And>a t. intends a t \<Longrightarrow> literal_reading a t"
  shows "\<not> (\<forall>x y. literal_reading w x \<longrightarrow> literal_reading w y \<longrightarrow> x = y)" using assms by blast

lemma a_truth_needed_for_faith_has_a_literal_ground_elsewhere:
  assumes "necessary t" "spiritual w t" "\<not> plain w t"
    "\<And>v x. necessary x \<Longrightarrow> spiritual v x \<Longrightarrow> \<exists>p. plain p x" "\<And>p x. plain p x \<Longrightarrow> argument_from p x"
  shows "\<exists>p. p \<noteq> w \<and> plain p t \<and> argument_from p t" using assms by metis

lemma the_arm_signifies_operative_power_in_the_literal_sense:
  assumes "intended arm = power_to_act" "\<And>w t. literal_reading w t \<longleftrightarrow> intended w = t" "power_to_act \<noteq> limb"
  shows "literal_reading arm power_to_act \<and> \<not> literal_reading arm limb" using assms by metis

end
