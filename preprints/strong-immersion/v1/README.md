# Finite graphs are well-quasi-ordered by strong immersion

[Paper](paper/paper.pdf) · [Source](paper/paper.tex) · [Lean proofs](lean/PrintedTopLevel.lean) · [Hexagon](https://hexagonmath.org/2612.04075v1)

The paper proves well-quasi-ordering by strong immersion for finite undirected graphs, including loops and parallel edges.

## Citation

```bibtex
@misc{strongimmersion2026,
  author = {Nielsen, Michael},
  title = {Finite graphs are well-quasi-ordered by strong immersion},
  year = {2026},
  howpublished = {Preprint, version 1},
  url = {https://github.com/cxhq/math/tree/strong-immersion-v1/preprints/strong-immersion/v1}
}
```

## Build and check

Run from this directory. The Python checks require NetworkX 3.7.

```sh
(cd lean && lake build)
python3 -B checks/run_all.py
```

See also the [Lean declarations](lean/scripts/table-declarations.txt).

Lean proves stronger forms of Propositions 2.4 and 4.4, Lemmas 3.2, 3.4, 4.1, 4.3 and 5.3, and the finite obstruction assertion.

## License

The paper and this README are licensed under [CC BY 4.0](../../../LICENSES/CC-BY-4.0.txt).

The Lean code and checks are licensed under [Apache-2.0](../../../LICENSES/Apache-2.0.txt).
