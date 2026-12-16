import Proofs.Discv5PacketEncodeARM64Resume

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def addressStep (s : State) (base : Addr) :=
  (s.writeReg64 .x1 (base + protocolOffset)).advancePC

def protocolArgs (s : State) (base : Addr) :=
  ((addressStep s base).writeReg64 .x2 6#64).advancePC

def protocolTrace (s : State) (base : Addr) : List (State × Instr) :=
  [(s,.adr false .x1 432),(addressStep s base,.moveWide .W64 .MOVZ .x2 6 0)]

theorem protocol_path (rel : Relocations base p calls) (start : Cursor base calls 48 s) :
    let t := protocolArgs s base
    Path base calls s (protocolTrace s base) t ∧ Cursor base calls 50 t ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = base + protocolOffset ∧
    t.readReg64 .x2 = 6#64 ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  let a := addressStep s base
  have c : Cursor base calls 49 a := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have h : (program base calls).evalInst (.adr false .x1 432) s = a := by
    change (s.writeReg64 .x1 (s.pc + 432#64)).advancePC = _
    rw [start.pc,sitePC,BitVec.add_assoc]
    rfl
  have last : Cursor base calls 50 (protocolArgs s base) := by
    refine ⟨start.live,?_,start.image⟩
    change a.pc + 4#64 = _
    rw [c.pc,sitePC,BitVec.add_assoc]
    rfl
  exact ⟨start.more rel rfl h (c.more rel rfl rfl (.done _)),last,rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
