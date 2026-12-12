import ImportedProofs.Discv5SendWhoareyouX86_64.Fragments

namespace Discv5.SendWhoareyou.X86_64

open X86
open Crypto.X86_64 (read64_write64)

set_option maxRecDepth 16384

inductive Callee
  | copyHeader | ctr | copyIV | copyMasked | sendPacket
  deriving DecidableEq

def Callee.site : Callee → Nat
  | .copyHeader => 94
  | .ctr => 112
  | .copyIV => 161
  | .copyMasked => 179
  | .sendPacket => 191

def Callee.destination (copy ctr send : Val) : Callee → Val
  | .copyHeader | .copyIV | .copyMasked => copy
  | .ctr => ctr
  | .sendPacket => send

def Callee.resume (call : Callee) (base : Val) : Val :=
  base + BitVec.ofNat 64 (call.site + 5)

def Callee.instruction (call : Callee) (base copy ctr send : Val) : Instr :=
  ⟨.call (.rel (call.destination copy ctr send - call.resume base)), 5⟩

theorem Callee.decoded (call : Callee) {base copy ctr send : Val} {edges : CallWords}
    (relocated : Relocations base copy ctr send edges) :
    decode (image edges) call.site = some (call.instruction base copy ctr send) := by
  cases call
  · exact relocated.copyHeader
  · exact relocated.maskHeader
  · exact relocated.copyIV
  · exact relocated.copyMasked
  · exact relocated.send

attribute [local irreducible] Mem.readSize Mem.writeSize

def called (s : Cpu) (target : Val) : Cpu :=
  let sp := s.regs.get .rsp - 8#64
  { s with regs := s.regs.set .rsp sp, mem := s.mem.writeSize .q sp (s.rip + 5#64), rip := target }

theorem Callee.execute (call : Callee) {base copy ctr send : Val} {s : Cpu}
    (live : s.ms = none) (site : s.rip = base + BitVec.ofNat 64 call.site)
    (target : canonical (call.destination copy ctr send) = true) :
    X86.step (call.instruction base copy ctr send) s = called s (call.destination copy ctr send) := by
  have next : s.rip + 5#64 = call.resume base := by
    rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have lands : call.resume base + (call.destination copy ctr send - call.resume base) =
      call.destination copy ctr send := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  simp [Callee.instruction, X86.step, Cpu.stopped, live, Cpu.push, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView]
  rw [next, lands, target]
  simp only [if_true, called, next, live]

theorem called_return (s : Cpu) (target : Val) :
    (called s target).mem.readSize .q ((called s target).regs.get .rsp) = s.rip + 5#64 := by
  simp only [called, Regs.get_set_same]
  exact read64_write64 _ _ _

end Discv5.SendWhoareyou.X86_64
