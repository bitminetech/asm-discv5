import ImportedProofs.Secp256k1Sign.RecordChangeFinalPathX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeLastFrameX86_64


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


variable {live : Address → Prop} {r v : Cpu}


structure Delivered (initial r t : Cpu) (live : Address → Prop)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (used : Nat) : Prop where
  back : t.rip = initial.rip + 126
  stack : t.regs.rsp = initial.regs.rsp - 56
  running : t.ms = none
  exit : SafeExit initial (skipRestore t)
  kept : Retained live r.mem.read (returnedState (skipRestore t)).mem.read
  post : ∃ bs, wire x req.writes sk = some bs ∧
    Appended (returnedState (skipRestore t)).mem.read buffer used bs ∧
    Outcome x req sk key (window initial.mem.read (rootPtr initial))
      (window (returnedState (skipRestore t)).mem.read (rootPtr initial)) used (some (action used bs))

theorem Issued.deliver {t tr snapshot} {c : Copy.X86_64.Grants}
    (h : Issued g actual initial s x req sk key buffer used a) (done : a.Done t tr)
    (off : ∀ q, live q → ¬LocalWrite s q ∧ ¬(actionBytes s).Contains q ∧ ¬(usedWord s).Contains q)
    (target : canonical (initial.rip + 152) = true)
    (prior : Retained live r.mem.read s.mem.read)
    (loan : StackLoan c initial live)
    (save : Saved initial r snapshot) :
    Delivered initial r t live x req sk key buffer used := by
  obtain ⟨back,stack,running,_,mem⟩ := h.closing done target
  obtain ⟨last,kept⟩ := h.retains done off target prior
  have endState := last.returned loan save kept
  refine ⟨back,stack,running,endState,?_,?_⟩
  · rw [endState.memory];exact kept
  · rw [endState.memory,mem]
    exact h.finish done

end Discv5.RecordChange.X86_64
