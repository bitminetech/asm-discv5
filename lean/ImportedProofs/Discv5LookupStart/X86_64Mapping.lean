import ImportedProofs.Discv5LookupStart.X86_64Loans
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure InsertMapping (authority : CandidateInsert.X86_64.Authority) (s : Cpu) (program : Address → Prop) : Prop where
  callerImage : CandidateInsert.X86_64.ImageLoaded s.rip s.mem
  equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (CandidateInsert.X86_64.equalPC s.rip) s.mem
  findImage : Discv5.CandidateFind.X86_64.ImageLoaded (CandidateInsert.X86_64.findPC s.rip) s.mem
  closerImage : Discv5.Model.Closer.X86_64.ImageLoaded (CandidateInsert.X86_64.closerPC s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (CandidateInsert.X86_64.copyPC s.rip) s.mem
  codeBelow : 11264 ≤ s.rip.toNat
  codeValid : ∀ r ∈ CandidateInsert.X86_64.code s.rip, r.Valid
  executable : ∀ r ∈ CandidateInsert.X86_64.code s.rip, CandidateInsert.X86_64.Executable authority.toAuthority r
  readable : ∀ r ∈ [CandidateInsert.X86_64.contextLoan s, CandidateInsert.X86_64.localLoan s, CandidateInsert.X86_64.nodeLoan s, CandidateInsert.X86_64.lookupLoan s, CandidateInsert.X86_64.stack s, CandidateInsert.X86_64.returnSlot s], CandidateInsert.X86_64.Readable authority.toAuthority r
  writable : ∀ a, (CandidateInsert.X86_64.stack s).Contains a ∨ (CandidateInsert.X86_64.tableLoan s).Contains a → authority.write a
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.exec (continuation s)
  bodyText : ∀ r ∈ CandidateInsert.X86_64.code s.rip, ∀ q, r.Contains q → program q
  backText : program (continuation s)
  separate : ∀ r ∈ CandidateInsert.X86_64.code s.rip, ¬ r.Contains (continuation s)

end Discv5.LookupStart.X86_64
