import ImportedProofs.Secp256k1Sign.RecordStartEventsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


theorem incoming_public {a b l s t} (left : BeforeAssets a l s) (right : BeforeAssets b l t)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (ptr : statePtr s = statePtr t) :
    incoming l s = incoming l t := by
  rw [incoming_view left,incoming_view right,pc,ptr,workPtr,workPtr,sp]
  exact congrArg (· ++ _) (reserve_public pc sp left.running right.running)

theorem loop_end {auth l base state work x sk start i history u}
    (path : Rounds auth l base state work x sk start i history u)
    (pc : start.rip = base + 35) (live : start.ms = none) (reg : start.regs.rbx = state)
    (target : canonical (base + 35) = true) :
    u.rip = base + 35 ∧ u.ms = none ∧ u.regs.rbx = state := by
  cases path with
  | zero => exact ⟨pc,live,reg⟩
  | succ _ _ one =>
    cases one with
    | pair _ _ _ second =>
      obtain ⟨stable,ip,_⟩ := advance_effect second.next.live second.next.atPC target second.next.index
      exact ⟨ip,stable.live,stable.stateReg.trans second.next.stateReg⟩

theorem loop_view {a auth l x sk s t trace history u}
    (before : BeforeAssets a l s)
    (start : Started l x sk s)
    (run : EncodedSequence (uintAuth a) x (sequenceCall l s) t trace)
    (path : Rounds auth l s.rip (statePtr s) (workPtr s) x sk (step initIndex t) x.entries.length history u) :
    parentTrace [initIndex] t ++ parentTrace gate u =
      [(s.rip+32,initIndex,[]),(s.rip+35,compareCount,[⟨false,statePtr s + 496,8⟩]),
       (s.rip+35+7,⟨.jcc .ae 51,2⟩,[])] := by
  have reg : t.regs.rbx = (sequenceCall l s).regs.rbx :=
    congrArg (a₁ := RLPUInt.X86_64.protectedState t)
      (a₂ := RLPUInt.X86_64.protectedState (sequenceCall l s)) (fun c : Cpu => c.regs.rbx) run.restored.2.2.2.symm
  obtain ⟨stable,pc,_⟩ := index_effect run.restored.2.2.1
  have ip : t.rip = s.rip + 32 := run.restored.1.trans start.reached.back
  rw [ip,BitVec.add_assoc] at pc
  obtain ⟨endPC,live,ptr⟩ := loop_end path pc stable.live (stable.stateReg.trans (reg.trans start.ptr)) before.repeatAt
  rw [gate_events live,endPC,ptr,show parentTrace [initIndex] t = [(t.rip,initIndex,[])] from rfl,ip];rfl

end Discv5.RecordBuild.X86_64
