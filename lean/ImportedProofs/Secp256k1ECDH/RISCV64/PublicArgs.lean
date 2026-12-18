import ImportedProofs.Secp256k1ECDH.RISCV64.PublicChild

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (observations)

private def setupTrace (pc sp : Addr) : List (List Access) :=
  [[.fetch pc 2, .write (sp + 0#64) .double],
   [.fetch (pc + 2#64) 2, .write (sp + 8#64) .double],
   [.fetch (pc + 2#64 + 2#64) 2, .write (sp + 16#64) .double],
   [.fetch (pc + 2#64 + 2#64 + 2#64) 2, .write (sp + 24#64) .double],
   [.fetch (pc + 2#64 + 2#64 + 2#64 + 2#64) 2],
   [.fetch (pc + 2#64 + 2#64 + 2#64 + 2#64 + 2#64) 2],
   [.fetch (pc + 2#64 + 2#64 + 2#64 + 2#64 + 2#64 + 2#64) 2],
   [.fetch (pc + 2#64 + 2#64 + 2#64 + 2#64 + 2#64 + 2#64 + 2#64) 4]]

theorem setup_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) :
    observations setupOps s = observations setupOps t := by
  change setupTrace s.pc (s.reg 2) = setupTrace t.pc (t.reg 2)
  rw [pc, stack]

theorem affine_setup_public {s t : CPU} (pc : s.pc = t.pc) :
    observations affineOps s = observations affineOps t := by
  change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64) 4]] =
    [[Access.fetch t.pc 2], [.fetch (t.pc + 2#64) 2], [.fetch (t.pc + 2#64 + 2#64) 4]]
  rw [pc]

end Discv5.Imported.Secp256k1ECDH.RISCV64
