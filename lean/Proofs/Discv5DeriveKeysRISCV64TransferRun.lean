import Proofs.Discv5DeriveKeysRISCV64ExpandSerial

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64 (Placement LinuxBoundary codeRegion)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

variable {piece : Piece} {t : CPU}

structure Resources (layout : LinkLayout) (s : CPU) : Prop extends Admitted layout s where
  copy : CopyImage s
  hash : ExpandImage (hmacBase layout s) s
  extractLink : (Setup.extract.link s).toNat % 2 = 0
  expandLink : (Setup.expand.link s).toNat % 2 = 0

structure Transfer (layout : LinkLayout) (piece : Piece) (s t v : CPU)
    (events : List Discv5.Copy.RISCV64.Access) : Prop where
  moved : Moved layout piece s t v
  native : ∃ memory place m out, CopyMapping memory place piece s ∧
    VirtualState memory m (moveEntry layout piece s t) ∧
    CopyRun piece s (moveEntry layout piece s t) v memory place m out events

end Discv5.DeriveKeys.RISCV64
