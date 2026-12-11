.PHONY: test lean check bridge
A := lean/.lake/build/bin/antzalean
test:
	cd crates && cargo test --release --workspace
lean:
	cd lean && lake build
# The checker on every shipped table and certificate; `mutants` shows it refuses altered ones.
check: lean
	$(A) groups data/groups.json
	$(A) certs data/inclusions.json
	$(A) mutants data/inclusions.json
	$(A) sublattices data/sublattices.json
	$(A) transforms data/transforms.json
	$(A) normalisers data/normalisers.json
	$(A) certs data/maximal_t.json
	$(A) kcerts data/maximal_k.json
	$(A) transforms data/identify.json
	$(A) domains data/domains.json
	$(A) certs data/examples/sr2scsbo6_folding.json
	$(A) certs data/folding.json
	$(A) certs data/supergroups.json
	$(A) certs data/folding_million.json
	$(A) complete data/groups.json data/sublattices.json
	$(A) maxt-complete data/groups.json data/maximal_t.json
	$(A) supergroups-complete data/examples/sr2scsbo6_p21n_supergroups.json
	$(A) certs data/examples/sr2scsbo6_p21n_supergroups.json
	$(A) certs data/c15/certs-2108194.json
	$(A) certs data/c15/certs-2225167.json
bridge:
	cd lean/bridge && lake exe cache get && lake build && lake env lean Ledger.lean
