import Arm64.Trusted.ISA.Semantics
import Models.Discv5StoreBEImage

namespace Discv5.StoreBE.ARM64

open Arm64

def instructions : List Instr :=
  [.bitfield .W64 .UBFM .x3 .x2 61 60,
   .cbz .W64 false .x3 20,
   .addSubImm .W64 .SUB .x3 .x3 8 false,
   .dataProc2 .W64 .LSRV .x4 .x1 .x3,
   .str .B8 .x4 (.PostIndex .x0 1),
   .b (-16),
   .ret .lr]

theorem image_decode : Image.arm64.map decode = instructions.map some := by
  decide +kernel

end Discv5.StoreBE.ARM64
