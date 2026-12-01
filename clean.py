"""Not very clean, just checks if the name appears in the whole file (ignoring scope)"""

from pathlib import Path
import glob
import re

agda_dir = Path(__file__).parent / "Plasmaduck"
targets = list(
    map(
        lambda p: agda_dir / p,
        glob.glob("**/*.agda", root_dir=agda_dir, recursive=True),
    )
)
assert (
    Path(
        "/home/joshuascardboardbox/Desktop/Agda/classical/Plasmaduck/Relation/DecStrictPartialOrder/Trees.agda"
    )
    in targets
)
# Known bugs:
# doesn't seek through all subdirectories somehow??? I added a star to the glob,
#   but I don't think that's the right fix since now it just searches one directory lower,
#   and it needs to search one down, meaning it won't find top-level files.


NEWLINE_REGEX = re.compile(" *\n")
ENDPAREN_REGEX = re.compile("\n *\\)")
KEYWORD_REGEX = re.compile("[ \n](using|renaming|hiding|as|public)[ \n]")
VARIABLE_REGEX = re.compile("( *)variable")


def escape(s: str) -> str:
    r = ""
    for c in s:
        if c in "\\^$.|?+*[](){}":
            r += "\\"
        r += c
    return r


def min_existing(*idx: int) -> int:
    """Takes indices from find function (which return -1 if not found), and returns the minimum of those that are not -1.
    If all inputs are -1, returns -1."""
    r: int | None = None
    for i in idx:
        if i == -1:
            continue
        if r is None:
            r = i
        else:
            r = min(r, i)
    if r is None:
        return -1
    return r


def count_parens(s: str, starting_count: int = 0) -> int:
    r: int = starting_count
    for c in s:
        if c == "(":
            r += 1
        elif c == ")":
            if r <= 0:
                raise ValueError(f'Close paren without open paren on line "{s}"')
            r -= 1
    return r


class ImportBlockIterator:
    def __init__(self, lines: list[str]):
        self.lines = lines
        self.next_line_idx = 0

    def __iter__(self):
        return self

    def __next__(self):
        if self.next_line_idx >= len(self.lines):
            raise StopIteration

        r = self.lines[self.next_line_idx]
        self.next_line_idx += 1

        if r.strip().startswith("open"):
            parens = count_parens(r)

            while self.next_line_idx < len(self.lines) and (
                parens > 0
                or re.match(
                    "using|hiding|renaming|as|public",
                    self.lines[self.next_line_idx].strip(),
                )
                is not None
            ):
                line = self.lines[self.next_line_idx]
                self.next_line_idx += 1

                parens = count_parens(line, parens)
                r += line

        return r


class EnumerateImportBlockIterator:
    def __init__(self, lines: list[str]):
        self.iter = ImportBlockIterator(lines)

    def __iter__(self):
        return self

    def __next__(self):
        i = self.iter.next_line_idx
        r = next(self.iter)
        j = self.iter.next_line_idx
        return i, j, r


def append_word(s: str, word: str) -> str:
    if s.endswith(" ") or s.endswith("("):
        return s + word
    else:
        return s + " " + word


class OpenBlock:
    def __init__(
        self,
        is_import: bool,
        name: str,
        as_name: str | None,
        public: bool,
        using_imports: list[str | None] | None = None,
        renaming_imports: list[str | None] | None = None,
        hiding_imports: list[str | None] | None = None,
        newline_before_using: bool = False,
        newline_before_renaming: bool = False,
        newline_before_hiding: bool = False,
    ):
        """Nones on the insides of lists represent newlines"""
        self.is_import = is_import
        self.name = name
        self.as_name = as_name
        self.public = public
        self.using_imports = using_imports
        self.renaming_imports = renaming_imports
        self.hiding_imports = hiding_imports
        self.newline_before_using = newline_before_using
        self.newline_before_renaming = newline_before_renaming
        self.newline_before_hiding = newline_before_hiding

        if using_imports is not None and hiding_imports is not None:
            raise ValueError("Both using and hiding in a single block")

    def _str_list_to_str(
        self, l: list[str | None], newline_with_prefix: str = "", indent: str = "    "
    ) -> str:
        r = "("

        semicolon = False
        proposed_whitespace = ""
        for item in l:
            if item is None:
                proposed_whitespace += newline_with_prefix + indent
            else:
                if semicolon:
                    r += ";"
                else:
                    semicolon = True
                r += proposed_whitespace
                proposed_whitespace = ""
                r = append_word(r, item)
        r += proposed_whitespace
        r += ")"
        return r

    def to_str(self, prefix: str = "", indent: str = "    ") -> str:
        """
        :prefix: the content of the line before the import (often for one-line where blocks).
        it will be converted to spaces for other lines

        :indent: the string to append for lines that i want to be more indented
        """
        newline_with_prefix: str = "\n" + (" " * len(prefix))

        if any(
            [
                self.newline_before_using,
                self.newline_before_renaming,
                self.newline_before_hiding,
            ]
        ):
            import_item_indent = indent + indent
        else:
            import_item_indent = indent
        r = prefix + "open"
        if self.is_import:
            r += " import"
        r += " " + self.name
        if self.as_name is not None:
            r += " as " + self.as_name
        if self.public:
            r += " public"

        if self.using_imports is not None:
            if self.newline_before_using:
                r += newline_with_prefix
                r += indent

            r = append_word(r, "using ")
            r += self._str_list_to_str(
                self.using_imports, newline_with_prefix, import_item_indent
            )

        if self.renaming_imports is not None:
            if self.newline_before_renaming:
                r += newline_with_prefix
                r += indent

            r = append_word(r, "renaming ")
            r += self._str_list_to_str(
                self.renaming_imports, newline_with_prefix, import_item_indent
            )

        if self.hiding_imports is not None:
            if self.newline_before_hiding:
                r += newline_with_prefix
                r += indent

            r = append_word(r, "hiding ")
            r += self._str_list_to_str(
                self.hiding_imports, newline_with_prefix, import_item_indent
            )

        return r + "\n"

    def __str__(self) -> str:
        return self.to_str()

    def __repr__(self) -> str:
        return f"OpenBlock(is_import={repr(self.is_import)}, name={repr(self.name)}, as_name={repr(self.as_name)}, public={repr(self.public)}, newline_before_using={repr(self.newline_before_using)}, newline_before_renaming={repr(self.newline_before_renaming)}, newline_before_hiding={repr(self.newline_before_hiding)}, using_imports={repr(self.using_imports)}, renaming_imports={repr(self.renaming_imports)}, hiding_imports={repr(self.hiding_imports)})"


def parse_block(line: str, start: int) -> list[str | None] | None:
    """
    :start: an index before or at the opening parenthesis.
    Optionally start can be -1 to indicate no parsing should be done.
    """

    if start != -1:
        l: list[str | None] = []
        start = 1 + line.find("(", start)
        end = line.find(")", start)
        i = start
        ending = False
        while i < end:
            # if the next thing is a newline, if it's preceeded only by spaces, parse it here
            # else if there has been no semicolon before, the list should stay empty
            # else parse a word

            match = NEWLINE_REGEX.match(line, i)
            if match is not None:
                l.append(None)
                i = match.end()

            j = line.find(";", i, end)
            if j == -1:
                j = end
                ending = True

            item_with_prefix = line[i:j].rstrip()
            item = item_with_prefix.lstrip()
            l.append(item)
            if ending:
                if ENDPAREN_REGEX.match(line, i + len(item_with_prefix)) is not None:
                    l.append(None)
            i = j + 1

        return l
    else:
        return None


def process_open_line(
    line_start_idx: int, line_end_idx: int, line: str, lines: list[str]
) -> str | bool:
    """Returns a bool when the line should not be included.
    The bool is True if we need to scan again (because an imported module was removed)
    """
    if not line.endswith("\n"):
        assert line_end_idx == len(lines), f"newline missing on non-EOF: {line}"
        line = line + "\n"
    using_imports: list[str | None] | None = parse_block(line, line.find("using"))
    renaming_imports_partial: list[str | None] | None = parse_block(
        line, line.find("renaming")
    )
    hiding_imports: list[str | None] | None = parse_block(line, line.find("hiding"))

    newline_before_using: bool = (
        True if re.search("\n *using[ \n]", line) is not None else False
    )
    newline_before_renaming: bool = (
        True if re.search("\n *renaming[ \n]", line) is not None else False
    )
    newline_before_hiding: bool = (
        True if re.search("\n *hiding[ \n]", line) is not None else False
    )
    public: bool = True if re.search("[\n ]public[ \n]", line) is not None else False

    i = line.find("import")
    is_import: bool = i != -1
    if i != -1:
        i += len("import")
    else:
        i = line.index("open") + len("open")

    match = KEYWORD_REGEX.search(line, i)
    if match is not None:
        name = line[i : match.start()].strip()
    else:
        name = line[i:].strip()

    match = re.search(" as ", line)
    if match is None:
        as_name: str | None = None
    else:
        i = match.end()
        j = line.find(" ", i)
        as_name: str | None = line[i:j]

    using_imports1: list[str | None] | None = []
    if public:
        using_imports1 = using_imports
    elif using_imports is None:
        using_imports1 = None
    else:
        for item_idx, item_name in enumerate(using_imports):
            if item_name is None:
                using_imports1.append(None)
            else:
                item_names = list(
                    filter(
                        lambda s: s != "",
                        item_name.removeprefix("module ").split("_"),
                    )
                )
                found = False
                for i, l in enumerate(lines):
                    if not (line_start_idx <= i and i < line_end_idx) and (
                        (
                            item_name.startswith("module ")
                            and ("open " + item_name.removeprefix("module ")) in l
                        )
                        or any(
                            re.search(f"[(){{}} \n_;.]{escape(n)}[(){{}} \n_;.]", l)
                            is not None
                            for n in item_names
                        )
                    ):
                        using_imports1.append(item_name)
                        found = True
                        break
                if not found:
                    # We're removing an item. If the item was proceeded and followed by None, then delete one of them.
                    if (len(using_imports1) > 0 and using_imports1[-1] == None) and (
                        item_idx + 1 < len(using_imports)
                        and using_imports[item_idx + 1] == None
                    ):
                        using_imports1.pop()

    hiding_imports1: list[str | None] | None = hiding_imports
    renaming_imports1: list[str | None] | None = []
    if public:
        renaming_imports1 = renaming_imports_partial
    elif renaming_imports_partial is None:
        renaming_imports1 = None
    else:
        for thing_idx, thing in enumerate(renaming_imports_partial):
            if thing is None:
                renaming_imports1.append(None)
            else:
                i = thing.index(" to ")
                name1 = thing[:i]
                name2 = thing[i + len(" to ") :]
                names = list(filter(lambda s: s != "", name2.split("_")))
                found = False
                for i, l in enumerate(lines):
                    if not (line_start_idx <= i and i < line_end_idx) and (
                        (name1.startswith("module ") and ("open " + name2) in l)
                        or any(
                            re.search(f"[(){{}} \n_;.]{escape(n)}[(){{}} \n_;.]", l)
                            is not None
                            for n in names
                        )
                    ):
                        renaming_imports1.append((f"{name1} to {name2}"))
                        found = True
                        break
                if not found:
                    # We're removing an item. If the item was proceeded and followed by None, then delete one of them.
                    if (
                        len(renaming_imports1) > 0 and renaming_imports1[-1] == None
                    ) and (
                        thing_idx + 1 < len(renaming_imports_partial)
                        and renaming_imports_partial[thing_idx + 1] == None
                    ):
                        renaming_imports1.pop()

                    if using_imports1 is None:
                        # If there are no using imports, name1 has become unguarded,
                        # which is probably bad if it was intentionally renamed away from that
                        # hence, we will move it to hiding
                        if hiding_imports1 is None:
                            hiding_imports1 = []
                        hiding_imports1.append(name1)

    if renaming_imports1 is not None and all(
        map(lambda s: s is None, renaming_imports1)
    ):
        renaming_imports1 = None

    # if the import is not used for anything, just delete the whole line
    if (
        not public
        and as_name is None
        and (
            using_imports1 is not None and all(map(lambda s: s is None, using_imports1))
        )
        and renaming_imports1 is None
    ):
        # Last-ditch search; maybe something uses the module name itself
        i = name.find(" ")
        if i == -1:
            qualified_name = name
        else:
            qualified_name = name[:i]

        found = False
        for i, l in enumerate(lines):
            if (
                not (line_start_idx <= i and i < line_end_idx)
                and re.search(
                    f"[(){{}} \n_;.]{escape(qualified_name)}[(){{}} \n_;.]", l
                )
                is not None
                and not ("open " + qualified_name in l)
                and not ("open import " + qualified_name in l)
                and not l.lstrip().startswith("open")
            ):
                found = True
                break

        if not found:
            return not is_import

    open_block = OpenBlock(
        is_import,
        name,
        as_name,
        public,
        using_imports1,
        renaming_imports1,
        hiding_imports1,
        newline_before_using,
        newline_before_renaming,
        newline_before_hiding,
    )
    return open_block.to_str(line[: line.index("open")])


def clean_file_once(lines: list[str]) -> list[str]:
    output_lines: list[str] = []
    for line_start_idx, line_end_idx, line in EnumerateImportBlockIterator(lines):
        if line.lstrip().startswith("open"):
            out = process_open_line(line_start_idx, line_end_idx, line, lines)
            if out is True:
                pass
            elif out != False:
                output_lines.append(out)
        else:
            match = VARIABLE_REGEX.match(line)
            if match is None:
                output_lines.append(line)
            else:
                output_lines.append(
                    match[1] + "private variable" + line[len(match[0]) :]
                )

    new_lines = "".join(output_lines).split("\n")
    while new_lines[-1] == "":
        new_lines.pop()
    for i, line in enumerate(new_lines):
        new_lines[i] = line.rstrip() + "\n"

    return new_lines


def clean_file(target: Path) -> None:
    with open(target, "r") as f:
        lines = f.readlines()

    rescan = True
    while rescan:
        print(f"cleaning {target}, which is {len(lines)} lines long")
        rescan = False
        output_lines = clean_file_once(lines)

        if all(map(lambda s: s[0] == s[1], zip(lines, output_lines))):
            rescan = False
            with open(target, "w") as f:
                f.writelines(output_lines)
        else:
            lines = output_lines
            rescan = True


for target in targets:
    clean_file(target)
