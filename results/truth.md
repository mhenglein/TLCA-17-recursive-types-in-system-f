# Verification of the propositional test

The [proof at c56e8e8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c56e8e8cbab891c08a4b9ab4229f17b53feef64f) passed `./formal/check.sh` in a fresh Git clone made with `--no-local` on 13 December 2026. The checkout stayed clean. Lean 4.33.1 with two threads verified the build, all twenty-six exact axiom sets, project kernel replay and fresh replay including imports. The [inventory](../formal/audit.json) reports exactly propext, Classical.choice and Quot.sound for each of `FrontierResearch.recursor_false`, `FrontierResearch.recursor_uninhabited` and `FrontierResearch.truth_controls`.

| Source | SHA-256 |
| --- | --- |
| [Root module](../formal/FrontierResearch.lean) | `1cae01f1c62db63c506c472f89864949695f38b89cee78781013286b25f95a16` |
| [Inventory](../formal/audit.json) | `90b637617f0c9f5511a60ef90aaf38b431dc6f0d58f739a368cea24639937a7d` |

One control proves the composition carrier true and excludes R there. A second proves every carrier of C009 false. Thus this test leaves work for the conversion argument. Tectonic rendered the paper and Poppler supplied page and link checks.

The nine-page paper contains 28 URL annotations. All 24 repository references resolve to files in this tree. The original problem, Geuvers PDF and arXiv record opened. Crossref confirms the [1999 DOI](https://api.crossref.org/works/10.1145/317636.317789), date and pages. The DOI target was inaccessible through the web reader and the earlier direct ACM request returned 403. The full 1999 definition remains unverified. See [the source audit](../sources/README.md).
