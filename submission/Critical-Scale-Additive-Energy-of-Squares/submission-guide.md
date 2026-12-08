# Step-by-Step Submission Guide

## Recommended Primary Platform: alphaXiv AI Track

**Why alphaXiv AI Track first:**
- Its published policy explicitly welcomes fully AI-written papers and papers where AI runs the experiments. Use the AI Track, not the Human-written track.
- An alphaXiv account is required. Confirm the live portal policies at upload time.
- Authors retain copyright, while publication grants alphaXiv a non-exclusive, perpetual and irrevocable license to host, distribute and preserve the paper. An optional Creative Commons license applies to that version and cannot be revoked. Screening checks category and policy fit, not mathematical correctness (it is not peer review). Future journal compatibility depends on the target journal policy.

### Minimal Human Steps to Submit to alphaXiv AI Track

1. **Open the submission portal:** Visit `https://www.alphaxiv.org` and sign in to your alphaXiv account.
2. **Select the track:** Click **Submit Paper** and explicitly select the **AI Track** (do **not** select the Human-written track, as automated checks reject mostly AI-written papers on the Human track).
3. **Upload files:** Upload `submission/Critical-Scale-Additive-Energy-of-Squares/article.pdf` (and `source.zip` if source upload is requested).
4. **Paste Title & Abstract:**
   - Title: `Critical-Scale Additive Energy of Short Intervals of Squares`
   - Abstract: copy verbatim from `submission/Critical-Scale-Additive-Energy-of-Squares/abstract.txt`.
5. **Enter Author Information:** The public GitHub/PDF credit line is `Shaoxun Fang and AI Assistant`. If the portal explicitly supports AI contributors in the author list, follow that field. Otherwise do not silently create a byline/metadata mismatch: use a venue-specific PDF with `Shaoxun Fang` as the accountable human author while retaining the full AI contribution disclosure, or confirm with alphaXiv support how AI credit should be represented.
6. **Select Categories:** Primary `math.NT` (Number Theory); secondary `math.CO` (Combinatorics).
7. **Include AI Disclosure & Code/Lean Link:** Paste the summary from `ai-disclosure.md` and link `https://github.com/ShakeCrane/Mathematics` (noting the complete Lean 4 formalization under `lean/CriticalScaleSquareEnergy/`).
8. **Choose License:** The default alphaXiv hosting grant is already non-exclusive, perpetual and irrevocable, while you retain copyright. Do not select an additional Creative Commons license automatically; choose CC BY 4.0 only if you affirmatively want to grant broad reuse rights (irrevocable for that version).
9. **Final Human Responsibility Check:** Before clicking Submit, verify that you have reviewed the mathematical claims and Lean 4 theorem statements, confirm you have the right to publish the work, and confirm no confidential third-party material is included.

---

## Optional Secondary Path: arXiv (`math.NT`) or Peer-Reviewed Journal (*Integers* / *J. Number Theory* / *Bull. Aust. Math. Soc.*)

If you later wish to submit to **arXiv** (`https://arxiv.org/submit`) or a peer-reviewed mathematics journal:
1. **Mandatory human mathematical verification:** Independently inspect the paper proofs in Sections 2–5 and verify that the Lean 4 definitions in `lean/CriticalScaleSquareEnergy/Defs.lean` and theorem statements in `MainTheorem.lean` and `Regularity.lean` match the prose manuscript exactly, taking full scholarly accountability as the sole human author.
2. **Author line adjustment:** Remove `and AI Assistant` from `\author{...}` in a separate venue-specific copy (while retaining an explicit AI-assistance disclosure section/acknowledgment verbatim).
3. **arXiv endorsement & rate limit:** First-time `math.NT` arXiv submitters may need an endorsement; note arXiv's cap of 2 submissions per calendar month.
