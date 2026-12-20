import ImportedProofs.Secp256k1Sign.RecordChangeIssuedX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeJourneyX86_64


namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.X86_64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {g : Grants} {actual : Nat} {s u : Cpu}

variable {initial second : Cpu} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication g actual s} {b : Publication g actual u}

open Crypto.ChaCha20.X86_64 (execute)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)

structure Closing (initial v : Cpu) : Prop where
  pc : v.rip = initial.rip + 152
  stack : v.regs.rsp = initial.regs.rsp - 56
  live : v.ms = none

def skipRestore (t : Cpu) := step ⟨.jmp (.rel 24),2⟩ t

theorem Issued.closing {t tr}
    (h : Issued g actual initial s x req sk key buffer used a) (done : a.Done t tr)
    (target : canonical (initial.rip + 152) = true) :
    t.rip = initial.rip + 126 ∧ t.regs.rsp = initial.regs.rsp - 56 ∧
    t.ms = none ∧ Closing initial (skipRestore t) ∧ (skipRestore t).mem = t.mem := by
  obtain ⟨live,ip,sp,_⟩ := _root_.X86_64.discv5_emit_record.equal.abi _ _ _ _ _ a.entry done.1
  have back := ip.trans h.back
  have stack : t.regs.rsp = initial.regs.rsp - 56 := by rw [sp,h.stack]; exact BitVec.sub_add_cancel _ 8
  have dst : t.rip + 26 = initial.rip + 152 := by rw [back,BitVec.add_assoc];rfl
  unfold skipRestore
  rw [skip t live (dst.symm ▸ target)]
  exact ⟨back,stack,live,⟨dst,stack,live⟩,rfl⟩

variable {r v : Cpu}

theorem Recovery.Restored.closing {tr} {grants : Copy.X86_64.Grants}
    (bad : Recovery.Failed initial r x req sk)
    (grant : Recovery.Grant grants initial.rip r)
    (run : Recovery.Restored initial.rip r v tr) :
    Closing initial v := by
  exact ⟨run.2.1,run.2.2.1.trans bad.stack,
    (congrArg Cpu.ms run.2.2.2.1).trans (Recovery.ready grant).live⟩

theorem Closing.finish (h : Closing initial v)
    (saved : RecordBuild.X86_64.Saved initial v) (live : initial.ms = none)
    (target : canonical (returnPC initial) = true) :
    Positioned (addresses initial) v .exit ∧
    Returned initial v (execute leave v) ∧ (execute leave v).mem = v.mem :=
  ⟨exit_position h.pc h.stack h.live,finish_frame saved live h.live target h.stack⟩

end Discv5.RecordChange.X86_64
