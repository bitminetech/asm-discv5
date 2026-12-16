import Equal.Discv5SendPacketX86_64
import ImportedProofs.Discv5SendMessage.X86_64Fixed

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 620000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open PacketEncode.X86_64 (fixedRegs)

section
open Discv5.Action.X86_64
private theorem action_return (s u : Cpu) : fixedRegs (returned s u) = fixedRegs u := by
  dsimp only [fixedRegs, Crypto.X86_64.platformState, returned, registerAt, popState, gapRemoved,
    arithmeticAt, Flags.add, Flags.fromResult]

private theorem action_emit (s : Cpu) : fixedRegs (emitted s) = fixedRegs (zeroedState s) := by
  dsimp only [fixedRegs, Crypto.X86_64.platformState, emitted, withKind, withSize, registerAt]

private theorem action_start (s : Cpu) :
    fixedRegs (firstBranch s) = fixedRegs s ∧ fixedRegs (entered s) = fixedRegs s := by
  constructor <;>
    dsimp only [fixedRegs, Crypto.X86_64.platformState, entered, secondArg, firstArg, storedCount,
      updatedCount, reservedAddress, firstBranch, comparison, clearedResult, subtractedCount,
      subtractedHeader, readHeader, copiedArgs, arithmeticAt, registerAt,
      Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush,
      Flags.add, Flags.sub, Flags.logic, Flags.fromResult]

private theorem zero_fixed (s : Cpu) : fixedRegs (Zero.X86_64.kept s) = fixedRegs s := rfl

theorem action_fixed {g extent} {t : Cpu} {trace}
    (entry : Action.X86_64.Entry g extent s) (run : Action.X86_64.Completed s t trace) :
    fixedRegs t = fixedRegs s := by
  have zero := X86_64.discv5_zero.equal
  rw [(Action.X86_64.Completed.unique entry run (canonical_run zero entry).1).1,action_return]
  by_cases enough : size s ≤ available s
  · rw [epilogueStart,if_pos enough]
    have kept : Discv5.Zero.X86_64.kept (zeroedState s) = Discv5.Zero.X86_64.kept (entered s) :=
      (zero.abi g (entered s) (zeroedState s) (zeroTrace s) (zero_entry entry enough) (zero_run entry enough)).1
    have fixed := congrArg fixedRegs kept
    rw [action_emit,← zero_fixed (zeroedState s),fixed,zero_fixed]
    exact (action_start s).2
  · rw [epilogueStart,if_neg enough]
    exact (action_start s).1

end

section
open Discv5.SendPacket.X86_64

private theorem queue_start (s : Cpu) : fixedRegs (actionEntryState s) = fixedRegs s := by
  dsimp only [fixedRegs, Crypto.X86_64.platformState, actionEntryState, beforeAction,
    alignedLength, adjusted, lengthLoaded, packetLocated, endpointSaved, scratchSaved,
    registerAt, Flags.logic, Flags.sub, Flags.fromResult,
    Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush]

private theorem queue_return (s u : Cpu) : fixedRegs (returned s u) = fixedRegs u := by
  dsimp only [fixedRegs, Crypto.X86_64.platformState, returned, popState, gapRemoved,
    arithmeticAt, registerAt, Flags.add, Flags.fromResult]

private theorem queue_short (s u : Cpu) : fixedRegs (rejectState s u) = fixedRegs u := rfl
private theorem queue_first (s u : Cpu) : fixedRegs (endpointEntryState s u) = fixedRegs u := by
  unfold fixedRegs Crypto.X86_64.platformState
  repeat' first | apply Prod.ext | rfl
private theorem queue_last (s u : Cpu) : fixedRegs (packetEntryState s u) = fixedRegs u := by
  unfold fixedRegs Crypto.X86_64.platformState
  repeat' first | apply Prod.ext | rfl
private theorem copied_fixed (s : Cpu) : fixedRegs (Copy.X86_64.kept s) = fixedRegs s := rfl

theorem queue_fixed {g actual} {t : Cpu} {trace}
    (entry : SendPacket.X86_64.Entry g actual s)
    (run : SendPacket.X86_64.Completed s t trace) :
    fixedRegs t = fixedRegs s := by
  have action := X86_64.discv5_action.equal
  have copy := X86_64.discv5_copy.equal
  by_cases fits : Fits s
  · obtain ⟨u,tr,⟨ok⟩⟩ := accepted_run action copy entry fits
    rw [(SendPacket.X86_64.completed_unique action entry run ok.completed).1,ok.exitState]
    have one := action_fixed (action_entry entry) ok.actionRun
    have two := congrArg fixedRegs (copy.abi _ _ _ _ ok.firstEntry ok.firstRun).1
    have three := congrArg fixedRegs (copy.abi _ _ _ _ ok.secondEntry ok.secondRun).1
    rw [copied_fixed,copied_fixed,queue_first] at two
    rw [copied_fixed,copied_fixed,queue_last] at three
    rw [queue_return,three,two,one,queue_start]
  · obtain ⟨u,tr,⟨short⟩⟩ := rejected_run action entry fits
    rw [(SendPacket.X86_64.completed_unique action entry run short.completed).1,short.exitState]
    rw [queue_return,queue_short,action_fixed (action_entry entry) short.actionRun,queue_start]

end

end Discv5.SendMessage.X86_64
