Working notes from the build of the pilot key generation and signing interfaces; kept for their technical detail.

# Image and refinement dependencies

1. **Images.verifyImage.** `Machine/Images.lean` here binds `verifyImage` to the ACCEPTED
   `verifyCode` because the accepted `LayoutVerify.lean` fails against the pilot verify image
   (`codeAt_VF_vf_start` word 0 and `codeAt_VF_ht_verify` word 1498 differ). The pilot `LayoutVerify`
   uses the alternative binding in `Images.lean` (pilot `verifyCode`), giving
   `verify_byteSize = 7420`, `algorithm_bytes = 19976` (both noted inline). Built and checked with the pilot
   line: `Machine.Images` compiles with all three pilot images (BUILD_EXIT=0, admission
   included). KeygenProof/SignProof do not mention `verifyImage`.

2. **Refines.lean** uses the keygen interface specified in MACHINE.md: `keygen_output h sk :
   (run .keygen sk).output = evalWithAnswerFn h (keygenIdeal sk)` (no `some <$>`), `keygen_compressions h sk :
   … = compBlocks h (keygenIdeal sk)`, `keygen_calls h sk : hashCalls h (run .keygen sk) = hashCalls h
   (keygenIdeal sk)`, `(keygen_execSim sk).hashCalls_eq h` still available. `output_refines`, `comp_refines`,
   `calls_dom` (keygen cases) must use these directly; `compBlocks_keygenIdeal` / `some <$> keygenIdeal` are gone.
   Sign exports keep their names and shapes (`sign_output`, `sign_compBlocks`, `sign_cycles`, `sign_execSim`).
