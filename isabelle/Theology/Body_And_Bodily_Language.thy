theory Body_And_Bodily_Language
  imports Aquinas_Simplicity Scriptural_Senses
begin

lemma the_first_way_excludes_a_body_as_its_unmoved_mover:
  assumes observed: "\<exists>m. moves m changed" and order: "wfP moves"
    and physical: "\<And>m e. body m \<Longrightarrow> moves m e \<Longrightarrow> \<exists>p. moves p m"
  shows "\<exists>r. in_series moves r changed \<and> \<not> (\<exists>p. moves p r) \<and> \<not> body r"
  using first_way[where moves=moves and changed=changed, OF observed order] physical by blast

lemma neither_a_living_nor_a_lifeless_body_can_be_unsurpassed:
  assumes "\<not> (\<exists>y. nobler y g)" "\<And>x. body x \<Longrightarrow> lives x \<Longrightarrow> \<exists>p. nobler p x"
    "\<And>x. body x \<Longrightarrow> \<not> lives x \<Longrightarrow> \<exists>y. body y \<and> lives y \<and> nobler y x"
  shows "\<not> body g" using assms by blast

lemma the_spiritual_predication_in_john_excludes_bodily_nature:
  assumes "spirit g" "\<And>x. spirit x \<Longrightarrow> \<not> body x"
  shows "\<not> body g \<and> \<not> (\<forall>x. spirit x \<longrightarrow> body x)" using assms by blast

datatype measure_word = DepthWord | HeightWord | LengthWord | BreadthWord
datatype measure_gloss = HiddenKnowledge | Excellence | Duration | Love | Incomprehensibility | PenetratingPower | Protection
fun first_gloss where "first_gloss DepthWord = HiddenKnowledge" | "first_gloss HeightWord = Excellence"
  | "first_gloss LengthWord = Duration" | "first_gloss BreadthWord = Love"
fun dionysian_gloss where "dionysian_gloss DepthWord = Some Incomprehensibility" | "dionysian_gloss LengthWord = Some PenetratingPower"
  | "dionysian_gloss BreadthWord = Some Protection" | "dionysian_gloss HeightWord = None"

lemma the_two_readings_of_job_distinguish_their_spiritual_referents:
  "(\<forall>d m. dionysian_gloss d = Some m \<longrightarrow> m \<noteq> first_gloss d) \<and> (\<forall>d. (dionysian_gloss d = None) = (d = HeightWord))"
proof -
  have a: "dionysian_gloss d = Some m \<Longrightarrow> m \<noteq> first_gloss d" for d m by (cases d) auto
  have b: "(dionysian_gloss d = None) = (d = HeightWord)" for d by (cases d) auto
  from a b show ?thesis by blast
qed

lemma dominion_can_specify_an_incorporeal_respect_of_likeness:
  assumes "basis_of_rule intellect" "\<And>f. basis_of_rule f \<Longrightarrow> bears_image f" "\<not> bodily intellect" "bodily shape"
  shows "(\<exists>f. bears_image f \<and> \<not> bodily f) \<and> intellect \<noteq> shape" using assms by metis

lemma the_eyes_of_the_lord_signify_intellectual_vision_without_an_organ:
  assumes "intended eyes = vision" "\<And>w t. literal_reading w t \<longleftrightarrow> intended w = t" "vision \<noteq> organ"
  shows "literal_reading eyes vision \<and> \<not> literal_reading eyes organ"
  by (rule the_arm_signifies_operative_power_in_the_literal_sense[where intended=intended]) (use assms in auto)

lemma posture_words_can_express_authority_and_strength_without_spatial_position:
  assumes "means sitting = authority" "means standing = strength" "\<not> spatial authority" "\<not> spatial strength"
    "authority \<noteq> strength"
  shows "\<not> spatial (means sitting) \<and> \<not> spatial (means standing) \<and> sitting \<noteq> standing" using assms by metis

lemma approach_in_affection_can_leave_place_unchanged:
  "\<exists>(place :: bool \<Rightarrow> unit) (toward_god :: bool \<Rightarrow> bool).
    place False = place True \<and> \<not> toward_god False \<and> toward_god True"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>t. t"]) simp

end
