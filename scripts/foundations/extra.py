"""Qualify the extra theory's four imports to reuse the compiled session."""
from pathlib import Path
import re

p = Path("isabelle/Theology/Aquinas_TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns.thy")
text = p.read_text()
assert text.count("  imports ") == 1
def qualify(m):
    return "  imports " + " ".join("Scholastic_Theology." + w for w in m[1].split())
(Path("output/audit-work") / p.name).write_text(re.sub(r"^  imports (.+)$", qualify, text, flags=re.M))
