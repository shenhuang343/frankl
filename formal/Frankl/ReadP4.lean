module

public import Frankl.PathTables
public import Frankl.TripleP4

/-!
# Verification from the generators of P4
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset

def rowsP4 : CubeFamily (Fin 9) := {{0,1,2}, {2,3,4}, {4,5,6}, {6,7,8}}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem read_P4 : reads P4 rowsP4 := by decide +kernel

end Frankl.RepeatedBlocks
