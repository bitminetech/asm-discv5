import ImportedProofs.Secp256k1Sign.RecordSignOutputARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 (State Memory)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Authority BorrowScope Address)
open Crypto.Secp256k1.Sign.ARM64
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.IDSign.ARM64 (Nested Loan Scheduled PublicAddresses)
set_option maxRecDepth 42000
set_option maxHeartbeats 4200000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference decodedEvents runDecoded

variable {fast os base a fpcr d e z} {s t u : State}

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Secp256k1.Sign.ARM64 (AcceptedResult)
attribute [local irreducible] tested framed

theorem rejected_rights (h : Rejected s t) (layout : CallerLayout s) : OutputRights s t := by
  intro j fit
  let p := s.readReg64 .x2 + BitVec.ofNat 64 j
  have eq : t.mem.cells p = s.mem.cells p := h.outside _ (layout.destination j fit)
  have same : CellsOnRange t.mem s.mem p 1 := by
    intro k hk
    rw [show k = 0 by omega,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
    exact eq
  refine ⟨?_,fun read => (canRead_cells_eq _ _ p 1 same).trans read⟩
  change t.mem.perm p = s.mem.perm p
  unfold Memory.perm
  rw [eq]

theorem serial_pair {other} (left : Invocation fast os base a s) (right : Invocation fast os base other t)
    (fp fp' : BitVec 32) (same : PublicCall s t) :
    ∃ o p ev, SignPath fast os base a fp s ev o ∧ SignPath fast os base other fp' t ev p ∧
      Crypto.Secp256k1.Sign.ARM64.SignResult s o ∧ Crypto.Secp256k1.Sign.ARM64.SignResult t p ∧ OutputRights s o ∧ OutputRights t p := by
  cases good : valid (inputValue s) with
  | false =>
    have bad := same.validity.symm.trans good
    obtain ⟨ev,first,second,bound,l,r⟩ := rejected_pair os left.front.entry right.front.entry
      left.front.code right.front.code same.stack same.key same.link good bad
    exact ⟨_,_,ev,.reject first bound,.reject second bound,l.result good left.front.layout,
      r.result bad right.front.layout,rejected_rights l left.front.layout,rejected_rights r right.front.layout⟩
  | true =>
    obtain ⟨d,e,x⟩ := left.front.accepted left.setup good
    obtain ⟨d',e',y⟩ := right.front.accepted right.setup (same.validity.symm.trans good)
    have c := x.front.entry
    have b := y.front.entry
    have init := x.front.replay
    rw [prefix_public c b same.stack same.key same.validity] at init
    obtain ⟨u,v,_,z,z',middle,middle',body,body'⟩ := x.start.middle_pair fp fp' y.start (c.setup b same)
    have l := body.result
    have r := body'.result
    have release : (Crypto.Secp256k1.Sign.finish z.value).status = (Crypto.Secp256k1.Sign.finish z'.value).status := by
      rw [body.exactResult,body'.exactResult]
      simpa only [expected] using same.status
    have table := l.held.pool.trans ((c.pool.trans b.pool.symm).trans r.held.pool.symm)
    obtain ⟨_,last,last',bound,out,out'⟩ := linked_return_pair c b (x.publish.exit l) (y.publish.exit r)
      (x.front.layout.return_ready c l) (y.front.layout.return_ready b r) l.pc r.pc
      l.active.context.scalar.point.code r.active.context.scalar.point.code
      same.stack table same.output same.link release
    have pre : (decodedEvents prefixCode t).length ≤ 1024 := by
      rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel
    have cert : AcceptedResult fast os base a s u _ d e z := ⟨x,body,out⟩
    have cert' : AcceptedResult fast os base other t v _ d' e' z' := ⟨y,body',out'⟩
    exact ⟨_,_,_,.accept (.run init middle last pre bound),.accept (.run y.front.replay middle' last' pre bound),
      cert.result,cert'.result,output_rights cert last,output_rights cert' last'⟩

end Discv5.RecordBuild.ARM64
