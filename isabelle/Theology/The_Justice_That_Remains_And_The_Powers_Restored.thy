theory The_Justice_That_Remains_And_The_Powers_Restored
  imports Moral_Virtues_In_Glory Aquinas_VitalPowers
begin

lemma agreement_about_marriage_does_not_transfer_every_predicate:
  "\<exists>(marries :: bool \<Rightarrow> bool) (bearsDisposition :: bool \<Rightarrow> bool).
    (\<not> marries True \<and> \<not> marries False) \<and> bearsDisposition True \<and> \<not> bearsDisposition False"
  by (rule exI[where x="\<lambda>_. False"], rule exI[where x="\<lambda>x. x"], simp)

lemma losing_the_occasions_of_mortal_courage_leaves_room_for_steadfast_adherence:
  assumes steadfast: "adheres p" and order: "\<forall>x. adheres x \<longrightarrow> ordered x" and peace: "\<not> inDanger p"
    and occasion: "\<And>x. facesDanger x \<Longrightarrow> inDanger x"
  shows "(ordered p \<and> \<not> facesDanger p) \<and> \<not> (\<forall>x. ordered x \<longrightarrow> facesDanger x)"
proof -
  have form: "ordered p \<and> \<not> inDanger p"
    by (rule formal_rational_order_can_persist_without_earthly_struggle[where adheres=adheres and rationalOrder=ordered and mortalDanger=inDanger and blessed=p, OF steadfast order peace])
  then show ?thesis using occasion by blast
qed

lemma adherence_and_subjection_can_remain_when_no_lesser_good_rivals_God:
  fixes rank :: "'g \<Rightarrow> nat"
  assumes "\<And>x. created x \<Longrightarrow> rank x < rank god" "\<And>x. pleases x \<Longrightarrow> \<not> harmful x" "adheres" "submits"
  shows "(\<not> (\<exists>x. created x \<and> rank god \<le> rank x)) \<and> adheres \<and> (\<not> (\<exists>x. harmful x \<and> pleases x)) \<and> submits"
  using assms by (metis not_le)

lemma a_persisting_will_can_exercise_justice_before_and_after_reunion:
  assumes "willSubsists apart \<and> willSubsists reunited" "submits apart \<and> submits reunited"
    "\<And>s. willSubsists s \<Longrightarrow> submits s \<Longrightarrow> actuallyJust s" "\<not> paysDebt apart"
  shows "(actuallyJust apart \<and> actuallyJust reunited) \<and> \<not> (\<forall>s. actuallyJust s \<longrightarrow> paysDebt s)"
  using assms by blast

lemma loss_of_an_organic_subject_leaves_a_sensitive_virtue_in_its_root:
  fixes power :: "'p" and compound soul :: "'s"
    and subjectOf rootOf :: "'p \<Rightarrow> 's"
    and actual rooted hasHabit habitInRoot :: "'p \<Rightarrow> bool"
  assumes subject: "subjectOf power = compound" and origin: "rootOf power = soul"
    and death: "\<not> survives compound" and life: "survives soul"
    and inheres: "\<forall>p. actual p \<longrightarrow> survives (subjectOf p)"
    and root: "\<forall>p. survives (rootOf p) \<longrightarrow> rooted p"
    and need: "\<And>p. hasHabit p \<Longrightarrow> actual p" and seed: "rooted power \<Longrightarrow> habitInRoot power"
  shows "(rooted power \<and> habitInRoot power) \<and> \<not> hasHabit power"
proof -
  have core: "\<not> actual power \<and> rooted power"
    by (rule a_sensory_power_remains_in_its_root_after_separation[where vision=power and compound=compound and soul=soul and subjectOf=subjectOf and rootOf=rootOf and survives=survives and actualPower=actual and virtualPower=rooted, OF subject origin death life inheres root])
  from core need seed show ?thesis by blast
qed

lemma restored_powers_and_obedience_allow_their_virtues_in_the_reunited_state:
  assumes "restored irascible \<and> restored concupiscible" "obeys irascible \<and> obeys concupiscible"
    "\<And>p. restored p \<Longrightarrow> obeys p \<Longrightarrow> apt p"
  shows "apt irascible \<and> apt concupiscible"
  using assms by blast

end
