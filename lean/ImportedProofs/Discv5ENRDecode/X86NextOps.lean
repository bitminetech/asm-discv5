import ImportedProofs.Discv5ENRDecode.X86KeyBranch

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

def bumpCount (t : Cpu) :=
  let p := t.regs.get .rsp + 16#64
  let v := t.mem.readSize .q p
  {t with
    mem := t.mem.writeSize .q p (v + 1)
    flags := Flags.inc .q v t.flags
    rip := t.rip + 5#64}

def skipChildren (t : Cpu) :=
  let v := t.mem.readSize .q (t.regs.get .rax + 24#64)
  {t with
    regs := t.regs.set .rcx (t.regs.get .rcx + v)
    flags := Flags.add .q (t.regs.get .rcx) v t.flags
    rip := t.rip + 4#64}

theorem run_bump (a : Authority) (t : Cpu) (live : t.ms = none)
    (read : DataPermitted a ⟨false, t.regs.get .rsp + 16#64, 8⟩)
    (write : DataPermitted a ⟨true, t.regs.get .rsp + 16#64, 8⟩) :
    Run a t [⟨.un .inc .q (.mem (baseAddress .rsp 16#64)), 5⟩] (bumpCount t) := by
  let p := t.regs.get .rsp + 16#64
  refine ⟨⟨⟨[⟨false, p, 8⟩, ⟨true, p, 8⟩], ?_, ?_⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress .rsp 16#64).addr t (t.rip + 5#64), 8⟩ :
      Crypto.ARM64.Imported.DataAccess), ⟨true, (baseAddress .rsp 16#64).addr t (t.rip + 5#64), 8⟩] = _
    rw [address_at]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro access (rfl | rfl)
    · exact read
    · exact write
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    simp [bumpCount, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
      address_at, show (baseAddress .rsp 16#64).lock = false from rfl, Value.trunc_q, Flags.addResult]

theorem run_skip (a : Authority) (t : Cpu) (live : t.ms = none)
    (read : DataPermitted a ⟨false, t.regs.get .rax + 24#64, 8⟩) :
    Run a t [⟨.bin .add .q (.reg .rcx) (.mem (baseAddress .rax 24#64)), 4⟩] (skipChildren t) := by
  refine ⟨⟨⟨[⟨false, t.regs.get .rax + 24#64, 8⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress .rax 24#64).addr t (t.rip + 4#64), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    simp [skipChildren, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
      Cpu.setFlags, address_at, show (baseAddress .rax 24#64).lock = false from rfl,
      Value.trunc_q, Value.writeView_q, Flags.addResult]

end Discv5.ENRDecode.X86_64
