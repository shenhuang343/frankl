module

public import Frankl.PathTables
public import Frankl.TripleP3

/-!
# Verification from the generators of P3
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset

def rowsP3 : CubeFamily (Fin 7) := {{0,1,2}, {2,3,4}, {4,5,6}}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem read_P3 : reads P3 rowsP3 := by decide +kernel

end Frankl.RepeatedBlocks
