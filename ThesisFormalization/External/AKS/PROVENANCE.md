# Expander proof provenance

The twelve Lean modules in this directory are the dependency closure of
`AKS.MGG.Spectral` from Geoffrey Irving's
[girving/aks](https://github.com/girving/aks) repository, pinned at commit
`c7fb62ed80a4a610f87f34db0082cadbd7c00c9f`.

`SOURCE_MANIFEST.json` records the upstream Git blob hashes and local SHA-256
hashes for all twelve files. The original files were checked against the
pinned upstream tree before recording the compatibility edits.

The upstream Apache 2.0 license is preserved in `LICENSE`. Original source
headers and mathematical statements are retained. This subset does not
include the optional native-evaluation certificate library or its data.

Local changes for Lean/Mathlib 4.35.0:

- Internal imports use the prefix `ThesisFormalization.External.AKS`.
- Each file carries a local-modification and license notice before its
  preserved original header.
- Eight integer-cast conversions in `MGG/DFT.lean` explicitly normalize
  casts and ring expressions after `convert`.

The spectral theorem is rebuilt locally. Its dependencies are subject to
the same full-project import-coverage and transitive-axiom audit as the
thesis modules. The only permitted axioms are `propext`, `Classical.choice`,
and `Quot.sound`. `RegularGraphBridge.lean` supplies the project's simple
graph and scalar Poincare interfaces; `MGGWitnesses.lean` supplies the
explicit witness family.
