import Proofs.Discv5DeriveKeysARM64Schedule
import Proofs.Discv5DeriveKeysARM64FirstTrace

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported

variable {s t u : State} {layout : LinkLayout} {h : Resources layout s}

theorem Sequence.first (m : Sequence h t) (w : Wrapper layout s) :
    StepsUntil (program s.pc layout) (fun q => q.pc = s.readReg64 .lr) s t :=
  (m.native w).beforeReturn _ ((m.native w).before w.external)

theorem Sequence.unique (m : Sequence h t) (w : Wrapper layout s)
    (run : StepsUntil (program s.pc layout) (fun q => q.pc = s.readReg64 .lr) s u)
    (link : u.pc = s.readReg64 .lr) : u = t :=
  firstReturn_unique run link (m.first w) m.completed.pc

end Discv5.DeriveKeys.ARM64
