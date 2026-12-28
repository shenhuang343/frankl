module

public import Frankl.PathTables
public import Frankl.TripleD2

/-!
# Verification from the generators of D2
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset

def rowsD2 : CubeFamily (Fin 4) := {{0,1,2}, {0,1,3}}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem read_D2 : reads D2 rowsD2 := by decide +kernel

end Frankl.RepeatedBlocks
