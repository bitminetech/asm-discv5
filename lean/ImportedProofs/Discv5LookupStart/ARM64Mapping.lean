import ImportedProofs.Discv5LookupStart.ARM64Loans
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure InsertMapping (s : State) (program : Address → Prop) : Prop where
  callerImage : CandidateInsert.ARM64.ImageLoaded s.pc s.mem
  equalImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (CandidateInsert.ARM64.equalAddress s.pc) s.mem
  findImage : Discv5.CandidateFind.ARM64.ImageLoaded (CandidateInsert.ARM64.findAddress s.pc) s.mem
  closerImage : Discv5.Model.Closer.ARM64.ImageLoaded (CandidateInsert.ARM64.closerAddress s.pc) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (CandidateInsert.ARM64.copyAddress s.pc) s.mem
  codeBelow : 11776 ≤ s.pc.toNat
  codeValid : ∀ r ∈ CandidateInsert.ARM64.code s.pc, r.Valid
  stackRead : ∀ i < 192, s.mem.canRead ((CandidateInsert.ARM64.stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (CandidateInsert.ARM64.stack s).base 192 = true
  scratchRead : s.mem.canRead (CandidateInsert.ARM64.scratchLoan s).base 8 = true
  localRead : s.mem.canRead (CandidateInsert.ARM64.localId s) 32 = true
  nodeRead : s.mem.canRead (CandidateInsert.ARM64.node s) 104 = true
  lookupRead : s.mem.canRead (CandidateInsert.ARM64.lookup s) (CandidateInsert.ARM64.lookupLoan s).size = true
  tableWrite : s.mem.canWrite (CandidateInsert.ARM64.tableLoan s).base (CandidateInsert.ARM64.tableLoan s).size = true
  returnAligned : (CandidateInsert.ARM64.returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (CandidateInsert.ARM64.returnPC s) 4 = true
  bodyText : ∀ r ∈ CandidateInsert.ARM64.code s.pc, ∀ q, r.Contains q → program q
  backText : ∀ j < 4, program (CandidateInsert.ARM64.returnPC s + BitVec.ofNat 64 j)
  separate : ∀ j < 4, ∀ r ∈ CandidateInsert.ARM64.code s.pc, ¬ r.Contains (CandidateInsert.ARM64.returnPC s + BitVec.ofNat 64 j)

end Discv5.LookupStart.ARM64
