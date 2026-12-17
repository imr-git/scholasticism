theory Fault_And_Its_Remedy
  imports Moral_Need_For_Grace Aquinas_SpiritualMinistry
begin

datatype wound_power = ReasonPower | WillPower | Irascible | Concupiscible

datatype wound = Ignorance | Malice | Weakness | Concupiscence

fun wound_of :: "wound_power \<Rightarrow> wound" where
  "wound_of ReasonPower = Ignorance" | "wound_of WillPower = Malice"
| "wound_of Irascible = Weakness" | "wound_of Concupiscible = Concupiscence"

fun subject_of :: "wound \<Rightarrow> wound_power" where
  "subject_of Ignorance = ReasonPower" | "subject_of Malice = WillPower"
| "subject_of Weakness = Irascible" | "subject_of Concupiscence = Concupiscible"

lemma the_four_wounds_in_the_inquiry_correspond_to_distinct_powers:
  shows "(\<forall>p. subject_of (wound_of p) = p) \<and> (\<forall>w. wound_of (subject_of w) = w) \<and>
    (\<forall>p q. wound_of p = wound_of q \<longrightarrow> p = q)"
proof -
  have left: "subject_of (wound_of p) = p" for p by (cases p) simp_all
  have right: "wound_of (subject_of w) = w" for w by (cases w) simp_all
  have inject: "wound_of p = wound_of q \<Longrightarrow> p = q" for p q by (metis left)
  from left right inject show ?thesis by blast
qed

lemma the_debt_of_aversion_can_endure_while_its_repair_remains_within_divine_power:
  fixes a :: "'act"
    and aversion losesCharity internal lasting divine :: "'act \<Rightarrow> bool"
  assumes fault: "aversion a"
    and endAsPrinciple: "(\<forall> x. aversion x \<longrightarrow> losesCharity x)"
    and repair: "(\<forall> x. losesCharity x \<longrightarrow> \<not> internal x)"
    and debt: "(\<forall> x. aversion x \<longrightarrow> \<not> internal x \<longrightarrow> lasting x)"
    and mercy: "divine a"
  shows "lasting a \<and> \<not> internal a \<and> divine a \<and> \<not> ((\<forall> x. lasting x \<longrightarrow> \<not> divine x))"
proof -
  have enduring: "lasting a"
    by (rule aversion_from_the_last_end_removes_the_internal_principle_of_repair[where aversion=aversion and losesCharity=losesCharity and internallyReparable=internal and enduringDebt=lasting and a=a, OF fault endAsPrinciple repair debt])
  have noInternal: "\<forall>x. aversion x \<longrightarrow> \<not> internal x" using endAsPrinciple repair by blast
  have possible: "\<not> internal a \<and> divine a"
    by (rule reparability_is_relative_to_an_internal_principle[where losesEnd=aversion and internallyReparable=internal and divinelyReparable=divine and a=a, OF fault noInternal mercy])
  from enduring possible show ?thesis by blast
qed

lemma pauls_saved_builder_excludes_reading_the_burnt_material_as_unremitted_mortal_fault:
  fixes builder :: "'person"
    and attachment removed foundation saved persistsInMortal :: "'person \<Rightarrow> bool"
  assumes material: "attachment builder \<and> removed builder"
    and retained: "foundation builder"
    and promise: "(\<forall> x. removed x \<longrightarrow> foundation x \<longrightarrow> saved x)"
    and galatians: "(\<forall> x. persistsInMortal x \<longrightarrow> \<not> saved x)"
  shows "attachment builder \<and> saved builder \<and> \<not> persistsInMortal builder \<and> \<not> ((\<forall> x. attachment x \<longrightarrow> persistsInMortal x))"
proof -
  have prior: "attachment builder \<and> saved builder"
    by (rule removable_material_can_leave_the_foundation_intact[where attachment=attachment and removed=removed and foundationRemains=foundation and saved=saved and a=builder, OF material retained promise])
  with galatians show ?thesis by blast
qed

lemma knowing_a_command_and_carrying_it_out_in_charity_have_distinct_conditions:
  fixes learner doer :: "'person"
    and instructed outward inCharity hasCharity grace :: "'person \<Rightarrow> bool"
  assumes taught: "instructed learner"
    and failure: "\<not> inCharity learner"
    and obeys: "outward doer"
    and manner: "inCharity doer"
    and charity: "(\<forall> x. inCharity x \<longrightarrow> hasCharity x)"
    and gift: "(\<forall> x. hasCharity x \<longrightarrow> grace x)"
  shows "outward doer \<and> grace doer \<and> learner \<noteq> doer \<and> \<not> ((\<forall> x. instructed x \<longrightarrow> inCharity x))"
proof -
  have good: "outward doer \<and> grace doer"
    by (rule fulfilling_a_command_in_charity_requires_grace[where outward=outward and meetsInCharity=inCharity and hasCharity=hasCharity and grace=grace and a=doer, OF obeys manner charity gift])
  with taught failure manner show ?thesis by blast
qed

lemma classifying_exterior_principles_leaves_room_for_a_fault_without_a_new_temptation:
  fixes episode :: "'episode"
    and urged disordered unrestrained sinful :: "'episode \<Rightarrow> bool"
  assumes desire: "disordered episode"
    and free: "unrestrained episode"
    and lapse: "(\<forall> e. disordered e \<longrightarrow> unrestrained e \<longrightarrow> sinful e)"
    and noPrompt: "\<not> urged episode"
  shows "\<not> ((\<forall> e. sinful e \<longrightarrow> urged e))"
proof -
  have witness: "\<exists>e. sinful e \<and> \<not> urged e"
    by (rule a_failure_of_free_restraint_can_occur_without_a_fresh_demonic_suggestion[where episode=episode and urgedByDevil=urged and disorderedAppetite=disordered and unrestrained=unrestrained and sinful=sinful, OF desire free lapse noPrompt])
  thus ?thesis by blast
qed

end
