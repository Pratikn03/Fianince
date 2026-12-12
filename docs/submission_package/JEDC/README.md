# Submission package for JEDC (draft; nothing has been submitted)

| File | Status |
|---|---|
| `cover_letter.md`, `highlights.txt`, `data_availability.md` | Drafts that match the current paper |
| `author_approval_register.md` | Explains how approvals are recorded |
| `approvals.json` | Appears when the first author records an approval; every entry is typed by the author it names |

Each author approves the exact version from a checkout of the repository:

```bash
python3 ceiling_suite/papers/paper1_jedc_short/author_signoff.py sign "Pratik Niroula"
```

The tool asks whether the author has read the three documents, checked the material the AI declaration lists, agrees with the contribution
statement and approves the version. `author_signoff.py status` shows who is missing. When all three approvals are complete and for the current
text, the next build prints them; a later change of the text makes them out of date.

Still open: the journal's current guide (its page refuses automated access), the review model and any fee; the archive deposit and its
identifier; the versions of ChatGPT and Gemini used.
