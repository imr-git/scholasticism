(* Load with isabelle process -d isabelle -l Scholastic_Theology
   -f scripts/check_theology_proofs.ML after building the session heap with -b. *)
local
  val directory = Path.explode "docs/theology";
  fun table name = File.read (directory + Path.basic name) |> split_lines
    |> filter_out (fn line => line = "") |> tl |> map (String.fields (fn c => c = #"\t"));

  fun project_theory base =
    (case filter (fn n => Long_Name.base_name n = base) (Thy_Info.get_names ()) of
       [name] => Thy_Info.get_theory name
     | _ => error ("Missing or ambiguous theory " ^ base));

  (* A declaration inside a locale also has a namespace between the theory
     and the short name. Keep the proof identity the theory exports. *)
  fun declarations thy =
    let val locals = Locale.get_locales thy |> map Long_Name.base_name;
        val thy_base = Context.theory_base_name thy;
        fun original (_, (name, _)) =
          let val ns = Long_Name.qualifier name
          in ns = thy_base orelse member (op =) locals (Long_Name.base_name ns) end;
    in Global_Theory.dest_thm_names thy |> filter original end;

  val files = File.read_dir directory |> filter (fn name =>
    (String.isPrefix "lombard-" name orelse String.isPrefix "aquinas-" name) andalso
    String.isSuffix ".tsv" name andalso not (String.isSuffix "-coverage.tsv" name));
  fun registered [unit, _, _, thy, names, _] =
        map (fn name => (unit, (thy, name))) (String.fields (fn c => c = #";") names)
    | registered _ = error "Malformed theology registry";
  val readings = maps (maps registered o table) files;
  val theories = map (#1 o #2) readings |> distinct (op =) |>
    map (fn base => let val thy = project_theory base in (base, (thy, declarations thy)) end) |> Symtab.make;
  fun lookup (base, name) =
    let val (thy, ids) = the (Symtab.lookup theories base);
        val (id, qualified) = (case filter (fn (_, (n, _)) => Long_Name.base_name n = name) ids of
          [entry] => entry | _ => error ("Missing or ambiguous declaration " ^ base ^ "." ^ name))
    in (thy, id, Global_Theory.get_thm_name thy (qualified, Position.none)) end;
  (* A name shared with a HOL constant can elaborate at a specialized type
     and still admit a proof. Check the quantified parameters against the
     corresponding Lean statements at the affected passages. *)
  val subject_parameters = [
    ("Moral_Candidates", "power_admits_misuse", "power"),
    ("Fullness_Of_Grace", "from_a_perfected_source_to_the_virtues_of_the_powers", "power"),
    ("Forms_And_Ends", "proportion_can_ground_pleasure_in_apprehension_through_formal_likeness", "power"),
    ("Angelic_Nature_And_Fault", "the_proposed_readings_of_the_work_in_job_allow_created_nature_without_created_malice", "ordering"),
    ("Adoption_And_Predestination", "the_temporal_grace_of_union_falls_under_prior_ordination", "union"),
    ("Personal_Union", "created_reality_of_the_union", "union"),
    ("Personal_Union", "merit_cannot_ground_the_principle_of_grace", "union"),
    ("Fittingness_Of_Incarnation", "personal_union_as_highest_communication", "union"),
    ("Fittingness_Of_Incarnation", "grounds_for_faith_hope_and_charity", "union"),
    ("Fittingness_Of_Incarnation", "gratuitous_union_and_humility_undercut_pride", "union")];
  fun check_parameter (base, name, parameter) =
    let val statement = Thm.prop_of (#3 (lookup (base, name)));
        val vars = map (#1 o #1) (Term.add_vars statement []);
    in member (op =) vars parameter orelse
       error ("Expected a quantified parameter " ^ parameter ^ " in " ^ base ^ "." ^ name) end;
  fun book prefix =
    let val entries = filter (String.isPrefix prefix o #1) readings |> map #2 |> distinct (op =);
        val thms = map (#3 o lookup) entries;
        val oracles = Thm_Deps.all_oracles thms |> map (#1 o #1) |> distinct (op =);
        val _ = null oracles orelse error ("Oracle dependencies in " ^ prefix ^ ": " ^ commas oracles);
    in writeln (prefix ^ " " ^ string_of_int (length thms) ^ " registered Isabelle proofs checked for oracles.") end;
  fun in_unit unit name =
    (case distinct (op =) (map #2 (filter (fn (u, (_, n)) => u = unit andalso n = name) readings)) of
        [entry] => lookup entry | _ => error ("Unregistered or ambiguous proof at " ^ unit ^ ": " ^ name));
  fun connection [u, source, v, application] =
    let val (_, required, _) = in_unit u source;
        val (thy, _, proof) = in_unit v application;
    in if exists (fn (id, _) => id = required) (Thm_Deps.thm_deps thy [proof]) then ()
       else error ("Missing Isabelle proof dependency: " ^ application ^ " uses " ^ source) end
    | connection _ = error "Malformed derivation row";
in
  val _ = List.app (ignore o check_parameter) subject_parameters;
  val _ = writeln ("Verified " ^ string_of_int (length subject_parameters) ^
    " theological parameters with names also used by HOL constants.");
  val _ = List.app book ["L.", "ST."];
  val _ = let val rows = table "derivations.tsv"
          in List.app connection rows; writeln ("Verified " ^ string_of_int (length rows) ^
             " source-to-application links in compiled Isabelle proofs.") end;
end;
