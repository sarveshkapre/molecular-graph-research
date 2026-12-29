import ChGraph
import Saturate
import Swap
import Hodge
import Sectors
import Stretch
import Comparison
import Trade
import Response
import Naph
import Dichotomy
import Minima
import Small
import Cages
import Induce
import Rings
import Threshold
/- Audit the public mathematical interface and all its transitive dependencies. -/
open Geodesics

#check Net.certified
#check Synthesis.realization
#check sharp_hierarchy
#check Lattice.classification
#check Recovery.threshold
#check Recovery.threshold_witness
#print axioms Pyrene.core_swap
#print axioms Pyrene.big_pair
#print axioms Pyrene.long_pair
#print axioms Pyrene.additional_pair
#print axioms Pyrene.strict_moments
#print axioms Pyrene.strict_single
#print axioms Pyrene.sharp
#print axioms Pyrene.shared_prediction
#print axioms Net.certified
#print axioms Net.invariant
#print axioms Net.cell_is_count
#print axioms Device.distinct
#print axioms Device.regular
#print axioms Device.bipartite
#print axioms Device.index_formula
#print axioms Device.by_bin
#print axioms Device.support
#print axioms Device.separates
#print axioms Rings.checks
#print axioms Rings.degree_bound
#print axioms Rings.sizes
#print axioms Rings.ring_moments
#print axioms Rings.distinct
#print axioms Ladder.valid
#print axioms Ladder.unit
#print axioms Synthesis.realization
#print axioms optimal
#print axioms FiniteDiff.divisor
#print axioms FiniteDiff.minimum
#print axioms sharp_hierarchy
#print axioms Lattice.classification
#print axioms Recovery.reconstruct
#print axioms Recovery.alternating_pair
#print axioms Recovery.threshold
#print axioms Recovery.threshold_witness
#print axioms Exchange.swap
#print axioms Cages.separation
#print axioms Cages.local_information
#print axioms Cages.distinct
#check Census.minimum_and_unique
#check Census.one_extra
#print axioms Census.minimum_and_unique
#print axioms Census.one_extra
#print axioms Census.attained

#check Bare.valid
#print axioms Bare.valid
#check Binary.represent
#print axioms Binary.represent
#check Lens.amplify
#print axioms Lens.amplify
#check Packed.isolated
#print axioms Packed.isolated
#check Parity.necessary
#print axioms Parity.necessary
#check Parity.volume
#print axioms Parity.volume
#check Packed.efficient
#print axioms Packed.efficient
#check Packed.compressed_sharp
#print axioms Packed.compressed_sharp
#check Packed.square_root_law
#print axioms Packed.square_root_law
#check Tarry.exact_order
#print axioms Tarry.exact_order
#check Tarry.flexible
#print axioms Tarry.flexible
#check Dyadic.detect
#print axioms Dyadic.detect
#check Dyadic.rigidity
#print axioms Dyadic.rigidity
#check Dyadic.fixed_gap
#print axioms Dyadic.fixed_gap
#check Tarry.dichotomy
#print axioms Tarry.dichotomy
#check Lex.optimal_routes
#print axioms Lex.optimal_routes
#check Lex.binary_routes
#print axioms Lex.binary_routes

#check Abacus.represent
#print axioms Abacus.represent
#check Slim.isolated
#print axioms Slim.isolated
#check Slim.resources
#print axioms Slim.resources
#check Peak.norm
#print axioms Peak.norm
#check Peak.low
#print axioms Peak.low
#check Peak.decay
#print axioms Peak.decay
#check Peak.high
#print axioms Peak.high
#check Peak.distinguish_subsets
#print axioms Peak.distinguish_subsets
#check Peak.cutoff
#print axioms Peak.cutoff
#check Peak.exact_order
#print axioms Peak.exact_order
#check Peak.resources
#print axioms Peak.resources
#check Peak.polynomial
#print axioms Peak.polynomial
#check Slim.polynomial
#print axioms Slim.polynomial
#check Kekule.pivot
#print axioms Kekule.pivot
#check Kekule.path_identity
#print axioms Kekule.path_identity
#check Kekule.equivalent
#print axioms Kekule.equivalent
#check Kekule.split_mass
#print axioms Kekule.split_mass
#check Naph.matched
#print axioms Naph.matched
#check Naph.distinction
#print axioms Naph.distinction

#check Cyclic.power
#print axioms Cyclic.power
#check Cyclic.lift
#print axioms Cyclic.lift
#check Cyclic.rigidity
#print axioms Cyclic.rigidity
#check Cyclic.span
#print axioms Cyclic.span
#check Cyclic.cover
#print axioms Cyclic.cover
#check Cyclic.trade
#print axioms Cyclic.trade
#check Cyclic.exponential
#print axioms Cyclic.exponential
#check Spectral.natural
#print axioms Spectral.natural
#check Spectral.all_pairs
#print axioms Spectral.all_pairs
#check Spectral.unique
#print axioms Spectral.unique
#check Spectral.paired
#print axioms Spectral.paired
#check Spectral.invariant
#print axioms Spectral.invariant
#check Spectral.accounting
#print axioms Spectral.accounting
#check Spectral.opposite
#print axioms Spectral.opposite
#check Spectral.sensitivity
#print axioms Spectral.sensitivity
#check Spectral.individual
#print axioms Spectral.individual
#check Saturate.two_bits
#print axioms Saturate.two_bits
#check Spectral.switch
#print axioms Spectral.switch
#check Spectral.reflected_gap
#print axioms Spectral.reflected_gap
#check Spectral.shifted_sensitivity
#print axioms Spectral.shifted_sensitivity
#check Hodge.complete
#print axioms Hodge.complete
#check Hodge.pythagoras
#print axioms Hodge.pythagoras
#check Sectors.contrast
#print axioms Sectors.contrast
#check Sectors.equations
#print axioms Sectors.equations
#check LocalRoutes.fork
#print axioms LocalRoutes.fork
#check LocalRoutes.ten
#print axioms LocalRoutes.ten
#check LocalRoutes.reach
#print axioms LocalRoutes.reach
#check LocalRoutes.four
#print axioms LocalRoutes.four
#check LocalRoutes.any
#print axioms LocalRoutes.any
#check LocalRoutes.Example.sharp
#print axioms LocalRoutes.Example.sharp
#check Honey.thin
#print axioms Honey.thin
#check Honey.threshold
#print axioms Honey.threshold
#check Honey.identifiability
#print axioms Honey.identifiability
#check LocalRoutes.stretch
#print axioms LocalRoutes.stretch
#check LocalRoutes.converse
#print axioms LocalRoutes.converse
#check LocalRoutes.sharp_stretch
#print axioms LocalRoutes.sharp_stretch
#check Sites.ties
#print axioms Sites.ties
#check Sites.optimum
#print axioms Sites.optimum
#check Sites.robust
#print axioms Sites.robust
#check Sites.compare_losses
#print axioms Sites.compare_losses
