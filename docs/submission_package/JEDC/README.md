# Submission package for JEDC (draft; nothing has been submitted)

| File | Status |
|---|---|
| `cover_letter.md`, `highlights.txt`, `data_availability.md` | Drafts that match the current paper |
| `author_approval_register.md` | What has been confirmed, by whom, and how |
| `author_confirmation_reported.json` | The first author's report of 12 December 2026 that all three authors read, reviewed and approved the text |
| `approvals.json` | Individual records; appears when the first author records an approval; every entry is typed by the author it names |

The paper's approval sentence rests on the first author's report. An author who also wants an individual record makes it from a checkout of the repository:

```bash
python3 ceiling_suite/papers/paper1_jedc_short/author_signoff.py sign "Pratik Niroula"
```

The tool asks whether the author has read the three documents, checked the material the AI declaration lists, agrees with the contribution
statement and approves the version. `author_signoff.py status` shows the individual records and the report. Both apply to one exact text: after
a change of the text the next build prints the open wording again until they are renewed.

Still open: the journal's current guide (its page refuses automated access), the review model and any fee; the archive deposit and its
identifier; the versions of ChatGPT and Gemini used.
