#!/usr/bin/env bash
# Source checks the compiler cannot make; `cargo dev lint` runs this. Prints
# each problem and exits with 1 when there is one.
set -uo pipefail
cd "$(dirname "$0")/.."

# The checker reads a module's tree only in that module's context, which
# `Checker::declaration` asserts; it reads another module by its entries.
# Outside tests it neither reads a declaration around that assert nor takes
# a tree by its module's number: its own module's tree is `module().ast`.
# shortcut: this is a grep; a tree reachable only through the module's
# context would let the compiler check it.
foreign_tree_reads() {
    local file found=0
    [ "$(grep -rn 'model::program::declaration(' crates/check/src | wc -l)" -eq 1 ] ||
        { echo "only \`Checker::declaration\` calls \`model::program::declaration\`"; found=1; }
    for file in $(find crates/check/src -name '*.rs' ! -name tests.rs ! -name testing.rs); do
        # An inline `mod tests {` is the file's last part.
        awk '/^#\[cfg\(test\)\]/ { getline after; if (after ~ /^mod tests \{/) exit;
            print; print after; next } { print }' "$file" |
            grep -nE 'modules\[[^]]*\]\s*\.ast\b' |
            grep -vE '\.ast\.file\b' | sed "s|^|$file:|" | grep . && found=1
    done
    return $found
}
# Rust skips a source file no `mod` line names, so a concept file left out
# of its crate's list builds clean and does nothing.
unlisted_files() {
    local file dir stem parent found=0
    for file in $(find crates -path '*/src/*' -name '*.rs' ! -path '*/src/bin/*' \
        ! -name lib.rs ! -name main.rs); do
        dir=${file%/*} stem=${file##*/} stem=${stem%.rs}
        if [ "$stem" = mod ]; then stem=${dir##*/} dir=${dir%/*}; fi
        if [ "${dir##*/}" = src ]; then parent="$dir/lib.rs $dir/main.rs"
        else parent="$dir.rs $dir/mod.rs"; fi
        # shellcheck disable=SC2086
        parent=$(ls $parent 2>/dev/null)
        # A `mod` line, not one in a comment: `// mod x;` names nothing.
        [ -n "$parent" ] && grep -qE "^\s*(pub(\([a-z ]+\))? )?mod $stem;" $parent ||
            { echo "$file: no \`mod $stem;\` names it"; found=1; }
    done
    return $found
}
failed=0
foreign_tree_reads || failed=1
unlisted_files || failed=1
exit $failed
