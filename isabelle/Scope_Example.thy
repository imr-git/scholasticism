theory Scope_Example
  imports DM_II_4
begin

text \<open>Six topics of thought. Actual existence is a separate predicate.\<close>
datatype topic = God | Intelligence | Possible_Horse | Quantity | Blindness | Heap

fun has_real_essence :: "topic \<Rightarrow> bool" where
  "has_real_essence God = True"
| "has_real_essence Intelligence = True"
| "has_real_essence Possible_Horse = True"
| "has_real_essence Quantity = True"
| "has_real_essence Blindness = False"
| "has_real_essence Heap = False"

definition direct :: "topic \<Rightarrow> bool" where
  "direct x \<longleftrightarrow> x \<noteq> Blindness \<and> x \<noteq> Heap"

definition substance :: "topic \<Rightarrow> bool" where
  "substance x \<longleftrightarrow> x = God \<or> x = Intelligence \<or> x = Possible_Horse"

definition immaterial :: "topic \<Rightarrow> bool" where
  "immaterial x \<longleftrightarrow> x = God \<or> x = Intelligence"

definition in_category :: "topic \<Rightarrow> bool" where
  "in_category x \<longleftrightarrow> x = Intelligence \<or> x = Possible_Horse \<or> x = Quantity"

interpretation sample: scope_evidence direct has_real_essence
    "\<lambda>x. x = Blindness" "\<lambda>x. x = Heap" substance immaterial in_category God
proof
  show "direct God" "substance God" "\<not> in_category God"
    by (simp_all add: direct_def substance_def in_category_def)
  show "\<exists>x. direct x \<and> \<not> substance x"
    by (intro exI[of _ Quantity]) (simp add: direct_def substance_def)
  show "\<exists>x. x = Blindness \<and> \<not> direct x" "\<exists>x. x = Heap \<and> \<not> direct x"
    by (simp_all add: direct_def)
qed

lemma real_being_fits: "adequate direct has_real_essence"
  unfolding adequate_def
proof
  fix x
  show "has_real_essence x \<longleftrightarrow> direct x" by (cases x) (simp_all add: direct_def)
qed

theorem adequate_iff_real_being:
  "adequate direct (sample.covers p) \<longleftrightarrow> p = Real_Being"
  using sample.only_real_being real_being_fits by (auto simp: adequate_def)

definition actually_exists :: "topic \<Rightarrow> bool" where
  "actually_exists x \<longleftrightarrow> x = God \<or> x = Intelligence \<or> x = Quantity"

interpretation senses: senses_of_being has_real_essence actually_exists
  by unfold_locales (auto simp: actually_exists_def)

theorem possible_horse: "senses.potential_only Possible_Horse"
  by (simp add: senses.potential_only_def actually_exists_def)

theorem actuality_is_inadequate: "\<not> adequate direct actually_exists"
  using senses.actual_existence_too_narrow[OF real_being_fits possible_horse] .

text \<open>Keep the seven proposals fixed, but restrict direct treatment to actuals.
  All four witnesses still work, although the catalogue now has no adequate proposal.\<close>
interpretation actual_only: scope_evidence actually_exists has_real_essence
    "\<lambda>x. x = Blindness" "\<lambda>x. x = Heap" substance immaterial in_category God
proof
  show "actually_exists God" "substance God" "\<not> in_category God"
    by (simp_all add: actually_exists_def substance_def in_category_def)
  show "\<exists>x. actually_exists x \<and> \<not> substance x"
    by (intro exI[of _ Quantity]) (simp add: actually_exists_def substance_def)
  show "\<exists>x. x = Blindness \<and> \<not> actually_exists x"
       "\<exists>x. x = Heap \<and> \<not> actually_exists x"
    by (simp_all add: actually_exists_def)
qed

theorem actual_only_no_adequate_proposal:
  "\<not> (\<exists>p. adequate actually_exists (actual_only.covers p))"
proof
  assume "\<exists>p. adequate actually_exists (actual_only.covers p)"
  then have "adequate actually_exists has_real_essence" by (rule actual_only.real_being_adequate)
  with possible_horse show False unfolding adequate_def senses.potential_only_def by blast
qed

end
