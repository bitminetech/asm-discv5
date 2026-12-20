import Proofs.Discv5DeriveKeysARM64Return
import Proofs.Discv5DeriveKeysConstants

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)

def ecdhBase (layout : LinkLayout) (s : State) := s.pc + BitVec.ofInt 64 (ecdhOffset layout)


end Discv5.DeriveKeys.ARM64
