.PHONY: test lean bridge
test:
	cd crates && cargo test --workspace
lean:
	cd lean && lake build
bridge:
	cd lean/bridge && lake exe cache get && lake build
