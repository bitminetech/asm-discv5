import ImportedProofs.Discv5ENRDecode.X86SignatureStep
import ImportedProofs.Discv5ENRDecode.CanonicalRecordGeometry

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

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Observation readBytes)
open Crypto.X86_64 (Event)
open EthLib.Networking.Enr (Enr)

variable {sig : Record} {src dst : Val} {events : List Observation} {record : Enr} {point : ByteArray}

def addRootLength (t : Cpu) :=
  let v := t.mem.readSize .q (t.regs.get .r14 + 16#64)
  {t with
    regs := t.regs.set .rax (t.regs.get .rax + v)
    flags := Flags.add .q (t.regs.get .rax) v t.flags
    rip := t.rip + 4#64}

theorem run_addRootLength (a : Authority) (t : Cpu) (live : t.ms = none)
    (read : DataPermitted a ⟨false, t.regs.get .r14 + 16#64, 8⟩) :
    Run a t [⟨.bin .add .q (.reg .rax) (.mem (baseAddress .r14 16#64)), 4⟩] (addRootLength t) := by
  refine ⟨⟨⟨[⟨false, t.regs.get .r14 + 16#64, 8⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress .r14 16#64).addr t (t.rip + 4#64), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    simp [addRootLength, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
      Cpu.setFlags, address_at, show (baseAddress .r14 16#64).lock = false from rfl,
      Value.trunc_q, Value.writeView_q, Flags.addResult]


def afterSignature (t : Cpu) :=
  {t with
    regs := t.regs.set .r15 (t.regs.get .r15 + 64#64)
    flags := Flags.add .q (t.regs.get .r15) 64#64 t.flags
    rip := t.rip + 4#64}

theorem run_afterSignature (a : Authority) (t : Cpu) (live : t.ms = none) :
    Run a t [⟨.bin .add .q (.reg .r15) (.imm 64), 4⟩] (afterSignature t) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
    Flags.addResult, Value.writeView_q, Value.trunc_q, afterSignature]

def contentStart (rows : Array Record) := (recordAt rows 1).offset + 64
def contentSize (wire : ByteArray) (rows : Array Record) := wire.size - contentStart rows
def contentPtr (s : Cpu) := workPtr s 72
def startLoaded (t : Cpu) := afterSignature (offsetOfSignature t .r15)
def endLoaded (t : Cpu) := addRootLength (loadWord (startLoaded t) .rax .r14 8 4)
def sizeComputed (t : Cpu) := subReg (endLoaded t) .rax .r15

theorem content_fits (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) : contentStart rows ≤ wire.size := by
  have fit := decode_rowsWithin parsed 1 shape.2.1.1
  rw [shape.2.1.2.2] at fit
  exact fit

end Discv5.ENRDecode.X86_64
