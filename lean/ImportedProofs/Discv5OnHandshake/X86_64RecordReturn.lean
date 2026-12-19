import ImportedProofs.Discv5OnHandshake.X86_64RecordExecution

namespace Discv5.ENRDecode.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

variable {base : Val} {layout : LinkLayout} {s t u v : Cpu} {a b : Authority}
  {xs ys : List Event} {n m : Nat}

private theorem header_word {mem ptr}
    (left : Rlp.Layout.WordAt mem ptr n m) {k : Nat}
    (right : Rlp.Layout.WordAt mem ptr n k) : m = k := by
  have same (i : Fin 8) := congrArg BitVec.toNat ((left.2 i).symm.trans (right.2 i))
  have a : m < 2^64 := left.1
  have b : k < 2^64 := right.1
  have e0 : m / 1 % 256 = k / 1 % 256 := same 0
  have e1 : m / 256 % 256 = k / 256 % 256 := same 1
  have e2 : m / 65536 % 256 = k / 65536 % 256 := same 2
  have e3 : m / 16777216 % 256 = k / 16777216 % 256 := same 3
  have e4 : m / 4294967296 % 256 = k / 4294967296 % 256 := same 4
  have e5 : m / 1099511627776 % 256 = k / 1099511627776 % 256 := same 5
  have e6 : m / 281474976710656 % 256 = k / 281474976710656 % 256 := same 6
  have e7 : m / 72057594037927936 % 256 = k / 72057594037927936 % 256 := same 7
  omega

theorem Invocation.same_record {d : Deployment layout}
    (x y : Invocation d) (same : x.cpu = y.cpu) : x.off = y.off ∧ x.wire = y.wire := by
  have h := x.encoded
  rw [same] at h
  obtain ⟨⟨_,_,_,_,off,count⟩,l⟩ := h
  obtain ⟨⟨_,_,_,_,off',count'⟩,r⟩ := y.encoded
  have atByte := header_word off off'
  have size := header_word count count'
  rw [atByte] at l
  refine ⟨atByte,ByteArray.ext (Array.ext size ?_)⟩
  intro j hj hk
  exact UInt8.toBitVec_inj.mp ((l ⟨j,hj⟩).symm.trans (r ⟨j,hk⟩))

end Discv5.ENRDecode.X86_64

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

theorem decode_segment {s t q ys} (x : ENRDecode.X86_64.Invocation (deployment l initial.rip c.record))
      (call : AtChild initial.rip l q .decode s)
      (work : q.work = l.scratch.base)
      (off : x.off = 24) (wire : x.wire = i.record)
      (entryState : x.cpu = s)
      (path : x.Completed ys t)
      (safe : ENRDecode.X86_64.SerialResult (deployment l initial.rip c.record).scope s t i.record ys) :
    Segment c i [.child .decode] s t := by
  refine ⟨⟨_,_,.single (.decode x entryState path)⟩,?_⟩
  intro trace v exec
  cases exec with
  | cons run rest =>
    cases rest
    cases run with
    | decode y start alt =>
      have same := entryState.trans start.symm
      obtain ⟨len,rfl⟩ := x.same_return y same path alt
      obtain ⟨ofs,recEq⟩ := x.same_record y same
      refine ⟨.single (.decode y call work (ofs.symm.trans off) (recEq.symm.trans wire)
        start alt ⟨safe.finished,safe.platform,len ▸ safe.bounded,?_,safe.preserved⟩),rfl⟩
      exact alt.path.safe y.grants

end Discv5.OnHandshake.X86_64
