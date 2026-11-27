CAMLPKGS = rocq-runtime.kernel,rocq_verified_extraction.plugin,rocq_verified_extraction_ocaml_ffi

test: extract_nat_zarith.vo

# The extracted program is compiled against this interface.
test_nat_zarith.cmi: test_nat_zarith.mli
	ocamlopt -c test_nat_zarith.mli

extract_nat_zarith.vo: extract_nat_zarith.v test_nat_zarith.cmi
	rocq compile extract_nat_zarith.v
