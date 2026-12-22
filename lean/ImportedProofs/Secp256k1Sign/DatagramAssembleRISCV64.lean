import ImportedProofs.Secp256k1Sign.DatagramCopies
import ImportedProofs.Secp256k1Sign.DatagramPreserveRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.Copy.RISCV64
open LeanRV64D

/-- Only the byte projection of physical RAM is used here. Access permissions
    remain those of the Sail call and its placement. -/
def ramView (p : Placement) (s : RegisterMachine) : Arm64.Memory :=
  ⟨fun q => some (none,virtualMemory p s q)⟩

variable {l : LinkLayout} {base sp : Word} {b : Buffers} {i : Input}
  {s t u v : RegisterMachine} {p : Placement} {xs ys}

theorem copies (valid : i.Valid) (space : CopySpace b i p.physical)
    (data : Encoded b i (ramView p s).read8)
    (entry : MoveEntry (b.fromSite (target l base .copyEndpoint) (base+48) sp) p s)
    (first : Call (target l base .copyEndpoint) s t xs)
    (setup : StagedView b i (packetMemory (normalize (ramView p t) b.scratch) b) (ramView p u))
    (next : MoveEntry (b.dataSite (target l base .copyPacket) (base+112) sp i.packet.size) p u)
    (second : Call (target l base .copyPacket) u v ys) :
    Stored b i (ramView p v) := by
  refine space.both (n := (ramView p t)) (u := (ramView p u)) valid data ?_ ?_ ?_
  · exact (entry.result first).1
  · exact setup
  · exact (next.result second).1

end Discv5.OnDatagram.RISCV64
