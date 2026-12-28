module

public import Frankl.PathTables
public import Frankl.TripleP2

/-!
# Verification from the generators of P2
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset

def rowsP2 : CubeFamily (Fin 5) := {{0,1,2}, {2,3,4}}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem read_P2 : reads P2 rowsP2 := by decide +kernel

end Frankl.RepeatedBlocks
