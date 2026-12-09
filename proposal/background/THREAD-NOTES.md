# Notes on two public discussion threads (paraphrased; post numbers given)

Thread 1, "Design for a Bitcoin cryptography upgrade" (the proposal; its first post is `PROPOSAL-first-post.md`):
- The stateless path is the standardized stateless hash-based algorithm with a custom parameter set (5,777 bytes at a
  budget of 2^40 signatures). The stated reason is reuse of existing implementations and of the existing analysis.
- Posts 16 and 42: hardware that implements the standardized algorithm still needs to support a custom parameter set
  to sign for this path; no shipping device does so today. Post 42 describes the stateless path as the stock algorithm
  with a few parameters changed, and says the stateful part is the newer construction.
- Post 50: under the current witness discount a one-input two-output spend costs about 154 virtual bytes with today's
  key path, about 290 with a 548-byte stateful signature, and about 1,600 with a 5,777-byte stateless signature
  (about ten times today's cost). The share of stateless spends therefore drives the average cost.
- Post 14: signature size and fee efficiency are raised as user concerns.

Thread 2, "Separate leaf types for ECC and PQC scripts":
- Proposes two script leaf versions: one for elliptic-curve signatures (the only one that can later be disabled) and
  one for post-quantum signatures, optionally hybrid.
- Post 2: if the post-quantum leaf version can accept new signature schemes later, a more modern hash-based scheme
  could be added there in the future.
- Post 15: multi-signature policies with this scheme are expensive because the signatures are large; the scheme has
  no public (unhardened) child-key derivation.
