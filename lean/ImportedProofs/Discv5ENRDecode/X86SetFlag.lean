import ImportedProofs.Discv5ENRDecode.X86Version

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

def setFlag (t : Cpu) (reg : GPR) (disp mask : Val) (n : Nat) : Cpu :=
  let p := t.regs.get reg + disp
  let value := t.mem.readSize .q p ||| mask
  {t with
    mem := t.mem.writeSize .q p value
    flags := Flags.logic .q value (t.oracle.bits t.oracle.cursor) t.flags
    oracle := t.oracle.draw.2
    rip := t.rip + BitVec.ofNat 64 n}

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem run_flag (a : Authority) (t : Cpu) (reg : GPR) (disp mask : Val) (n : Nat)
    (live : t.ms = none)
    (read : DataPermitted a ⟨false, t.regs.get reg + disp, 8⟩)
    (write : DataPermitted a ⟨true, t.regs.get reg + disp, 8⟩) :
    Run a t [⟨.bin .or .q (.mem (baseAddress reg disp)) (.imm mask), n⟩] (setFlag t reg disp mask n) := by
  let p := t.regs.get reg + disp
  refine ⟨⟨⟨[⟨false, p, 8⟩, ⟨true, p, 8⟩], ?_, ?_⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress reg disp).addr t (t.rip + BitVec.ofNat 64 n), 8⟩ :
      Crypto.ARM64.Imported.DataAccess), ⟨true, (baseAddress reg disp).addr t (t.rip + BitVec.ofNat 64 n), 8⟩] = _
    rw [address_at]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro access (rfl | rfl)
    · exact read
    · exact write
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    simp [setFlag, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, address_at, show (baseAddress reg disp).lock = false from rfl, Value.trunc_q, Oracle.draw]

end Discv5.ENRDecode.X86_64
