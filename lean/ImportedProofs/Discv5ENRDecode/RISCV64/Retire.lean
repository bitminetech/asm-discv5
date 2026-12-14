import ImportedProofs.Discv5ENRDecode.RISCV64.Operations

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


theorem LocalOp.retire {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {ast : instruction} {op : LocalOp}
    (view : VirtualState layout m s)
    (even : s.pc.toNat % 2 = 0) (valid : op.valid = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (half : HalfData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (pair : op.halfRead s)
    (projection : localOp op.width ast = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize width : op.width = bytes at profile data half projection ⊢
  unfold localOp at projection
  split at projection
  next imm b d =>
    obtain rfl := Option.some.inj projection
    subst bytes
    exact userHalf view data half b d imm pair.1 pair.2
  next imm b d =>
    obtain rfl := Option.some.inj projection
    subst bytes
    exact userORI view d b imm
  next =>
    obtain ⟨inner, matched, rfl⟩ := Option.map_eq_some_iff.mp projection
    subst bytes
    exact Discv5.SendWhoareyou.RISCV64.aesProjected view even valid profile data permissions matched

end Discv5.ENRDecode.RISCV64
