.PHONY: audit-agent

audit-agent:
ifndef TARGET
	$(error usage: make audit-agent TARGET=codex-cli SRC=examples/codex-cli-fixture [MODE=extract|replay-committed])
endif
ifeq ($(MODE),replay-committed)
else
ifndef SRC
	$(error usage: make audit-agent TARGET=codex-cli SRC=examples/codex-cli-fixture [MODE=extract|replay-committed])
endif
endif
	cargo build --release --bin legitimacy-audit-agent
	target/release/legitimacy-audit-agent --target "$(TARGET)" \
		$(if $(MODE),--mode "$(MODE)") $(if $(SRC),"$(SRC)") $(ARGS) || { \
		status=$$?; \
		[ "$$status" -eq 1 ] || exit "$$status"; \
	}
