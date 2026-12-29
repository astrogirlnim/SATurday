# Owner sign-offs for the gate's locked files

The gate reads this table. It needs a row for every changed or removed line of
`scripts/statement_lock.txt`, every name added to `scripts/open_pins.txt`, and every name removed
from `scripts/accepted_declarations.txt`, in any commit since the gate was introduced. A row counts only when
the date and the owner's words are both filled in. **Only the owner fills those two columns.** An
agent may draft the first four, with a before and after diff of the statement.

The first version of the lock and pin list is a baseline and has no rows: it records what the
statements were when the gate was built, not that the owner reviewed each one.

| file | name | old | new | date | owner's words |
|---|---|---|---|---|---|
