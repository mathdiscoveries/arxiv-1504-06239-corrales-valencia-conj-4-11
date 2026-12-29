# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact integer and rational verification script for Proof of Conjecture 4.11 on Reduced Universal Grobner Bases of Critical Ideals of Trees (arXiv:1504.06239v2). | Sections 1, 6, 7 | 1 s |
| `paper/figures/make_diagonal_scaling.py` | Draw the exact diagonal scaling separation on T_7 at print scale. | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Generate 1:1 print-scale Page-1 hero banner (6.51 in x 1.88 in, 300 DPI) for Proof of Conjecture 4.11 on Reduced Universal Grobner Bases of Critical Ideals of Trees. | not named in the text | 1 s |
| `paper/figures/make_proof_architecture.py` | Draw the proof architecture and Lean 4 dependency graph for CorralesValenciaConj411 at print scale (8 compared statements). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-28-v4 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c3914138dbef95be85a87cf07904842a629d9e675222a859a110be72ae98afaa`; of this copy: `674dcd5679a47b02645fef0e7746e6dbd119bd18d50f937f4d5984263c8be8ba`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
