-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Algebra.Knot.MultiVirtualTwinZetaEightFaithfulnessRefutation

/-- Refute Question 4.3 by the fixed counterexample at three colors and three
strands, with a = 2, b = 1 and y constantly 1. The upstream proof specializes
the universal hypothesis to those parameters. The commutator of the two
same-position color products, with colors (0, 1) and (0, 2), has nonidentity
image in the four-point permutation detector. The prescribed representation
sends both products to diagonal matrices, so it kills the commutator. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ D5.S3.Quantum.Algebra.Knot.MultiVirtualTwinZetaEightFaithfulnessRefutation.claim
  exact D5.S3.Quantum.Algebra.Knot.MultiVirtualTwinZetaEightFaithfulnessRefutation.result
