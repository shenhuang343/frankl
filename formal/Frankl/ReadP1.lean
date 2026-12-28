module

public import Frankl.PathTables
public import Frankl.TripleP1

/-!
# Verification from the generators of P1
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset

def rowsP1 : CubeFamily (Fin 3) := {{0,1,2}}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem read_P1 : reads P1 rowsP1 := by decide +kernel

end Frankl.RepeatedBlocks
