module

public import Frankl.PathTables
public import Frankl.TripleD4

/-!
# Verification from the generators of D4
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset

def rowsD4 : CubeFamily (Fin 8) := {{0,1,2}, {0,1,3}, {2,4,5}, {5,6,7}}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem read_D4 : reads D4 rowsD4 := by decide +kernel

end Frankl.RepeatedBlocks
