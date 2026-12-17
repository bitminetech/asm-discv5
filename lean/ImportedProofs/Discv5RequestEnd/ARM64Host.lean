import ImportedProofs.Discv5RequestEnd.Loans
import ImportedProofs.Discv5RequestEnd.ARM64Needle
namespace Discv5.NodeFind.ARM64
open Arm64 Discv5.Baseline

structure RequestEndHost (code : Address → Prop) (s : State) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeValid : (calleeCode s).Valid
  calleeBelow : 7808 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  contextRead : s.mem.canRead (context s) 8 = true
  needleRead : Discv5.Model.ByteEqual.ARM64.readable s.mem (needle s) 32
  markerRead : ∀ i < slotCount, s.mem.canRead (slotAddress (table s) i + 104#64) 1 = true
  identifierRead : ∀ i < slotCount, occupied s.mem (slotAddress (table s) i) = true →
    Discv5.Model.ByteEqual.ARM64.readable s.mem (slotAddress (table s) i + 0#64) 32
  returnOutside : ¬(callerCode s).Contains (returnPC s) ∧ ¬(calleeCode s).Contains (returnPC s)
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  text : ∀ q, (callerCode s).Contains q ∨ (calleeCode s).Contains q → code q

end Discv5.NodeFind.ARM64

namespace Discv5.CandidateFind.ARM64
open Arm64 Discv5.Baseline
open Discv5.Reference.CandidateFind

structure RequestEndHost (code : Address → Prop) (s : State) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeValid : (calleeCode s).Valid
  calleeBelow : 11456 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  countRead : s.mem.canRead (countAddress s) 8 = true
  needleRead : Discv5.Model.ByteEqual.ARM64.readable s.mem (needle s) 32
  candidateRead : ∀ i < count s,
    Discv5.Model.ByteEqual.ARM64.readable s.mem (slotAddress (lookup s) i) 32
  returnOutside : ¬(callerCode s).Contains (returnPC s) ∧ ¬(calleeCode s).Contains (returnPC s)
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  text : ∀ q, (callerCode s).Contains q ∨ (calleeCode s).Contains q → code q

end Discv5.CandidateFind.ARM64

namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : State} {dest stop : Address}

theorem Handoff.find_stack (call : Handoff l code s u dest stop)
    (o : Start l i book d code initial) (hit : (NodeFind.ARM64.stack u).Contains q) :
    LookupStart.Below l q := by
  obtain ⟨low,_,hi⟩ := call.bounds o
  change (u.sp-96#64).toNat ≤ q.toNat ∧ q.toNat < (u.sp-96#64).toNat + 96 at hit
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ u.sp.toNat; omega),
    show (96#64).toNat = 96 by rfl] at hit
  unfold LookupStart.Below
  omega

theorem Handoff.search_stack (call : Handoff l code s u dest stop)
    (o : Start l i book d code initial) (hit : (CandidateFind.ARM64.stack u).Contains q) :
    LookupStart.Below l q :=
  call.find_stack o hit

end Discv5.RequestEnd.ARM64
