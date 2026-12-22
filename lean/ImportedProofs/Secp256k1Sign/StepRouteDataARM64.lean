import ImportedProofs.Secp256k1Sign.StepBoundarySafeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


set_option linter.unusedSimpArgs false

theorem decisions_data (s : State) (k : Word) :
    cursorData (decisions k) s = List.replicate (decisions k).length ([]) ∧
      (decisions k).length ≤ 9 := by
  simp only [decisions,routeTests,choices,checks,argCode]
  split_ifs <;> exact ⟨rfl,by decide⟩

def pollRows : ReadRows := [[],[]]

theorem poll_data (s : State) : cursorData loopCode s = pollRows := by
  rfl

def issueRows (cursor : Word) : ReadRows :=
  [[],[⟨false,cursor,8⟩],[],[⟨false,cursor+8,8⟩],[],[]]

open Discv5.IDVerify.ARM64 (move_effect)
open Crypto.X25519.Mul.ARM64 (mov)

theorem rows_cons (i : Instr) (xs : List Instr) (s : State) :
    cursorData (i :: xs) s = dataAccesses i s :: cursorData xs (runDecoded [i] s) := rfl

theorem issue_data (s : State) :
    cursorData issue s = issueRows (position s) := by
  rw [issue,rows_cons,move_effect s 27 24]
  simp (config := {decide := true}) [issueRows,cursorData,dataAccesses,evalAddrMode,execInstWithSvc,
    execAddSubShift,execLdr,execStr,checkAddrSPAligned,State.advancePC,State.readReg64,State.writeReg64,RegFile.read,
    RegFile.write,State.setMem,State.writeReg,MemWidth.bytes,execMoveWide,position,Crypto.X25519.Mul.ARM64.mov]
  all_goals split_ifs <;> rfl

theorem dispatch_data (s : State) :
    cursorData (dispatchOps s) s =
      issueRows (position s) ++ List.replicate (decisions (kindWord s)).length ([]) := by
  rw [dispatchOps,cursorData_append,issue_data,(decisions_data _ _).1]

theorem tail_data (s : State) : cursorData tailMove s = [[]] := rfl

theorem success_data (s : State) : cursorData successOps s = [[]] := rfl

end Discv5.Step.ARM64
