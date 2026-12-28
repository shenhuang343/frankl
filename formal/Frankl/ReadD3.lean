module

public import Frankl.PathTables
public import Frankl.TripleD3

/-!
# Verification from the generators of D3
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset

def rowsD3 : CubeFamily (Fin 6) := {{0,1,2}, {0,1,3}, {2,4,5}}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem read_D3 : reads D3 rowsD3 := by decide +kernel

end Frankl.RepeatedBlocks
