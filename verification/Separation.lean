module

public import Separation.Average
public import Separation.Block
public import Separation.Dyadic
public import Separation.Information
public import Separation.Levels
public import Separation.LogRatio
public import Separation.Merge
public import Separation.Mixer
public import Separation.Pair
public import Separation.Pairing
public import Separation.Penalty
public import Separation.Removal
public import Separation.Sequence
public import Separation.Signed
public import Separation.Sparse
public import Separation.Support
public import Separation.Swaps
public import Separation.Tree
public import Separation.Trials

/- Axiom reports for the discrete separation lemmas. The existence of a
   separating family of transforms is still an input to UpperBound. -/

#print axioms SignInfo.l1_le
#print axioms SignDyadic.zero_mass
#print axioms SignDyadic.concentration_of_info
#print axioms SignDyadic.merge_identity
#print axioms SignDyadic.exists_sparse_level
#print axioms SignPairing.pairing_moment
#print axioms SignPairing.mutualInfo_moment
#print axioms SignPairing.simultaneous_pairings
#print axioms SignSupport.uniform_heavy_tuple
#print axioms SignTrials.exists_good
#print axioms SignDyadic.signed_mutualInfo
#print axioms SignPairing.signed_moment
#print axioms SignDyadic.signed_merge_identity
#print axioms SignSparse.orthogonal_count
#print axioms SignSparse.small_parameters
#print axioms SignSparse.sparse_exponential
#print axioms SignSwaps.exists_good
#print axioms SignSwaps.exists_good_exp
#print axioms SignPairing.simultaneous_info
#print axioms SignDyadic.cost_telescope
#print axioms SignDyadic.sparse_from_inputs
#print axioms SignMixer.exists_mixer
#print axioms SignMixer.exists_mixer_distance
#print axioms SignBlock.inverse_error
#print axioms SignBlock.inverse_small_error
#print axioms SignBlock.mem_exceptional
#print axioms SignBlock.remove_exceptions
