import ImportedProofs.Secp256k1Sign.RecordSeedARM64
import Equal.Discv5CopyARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.Copy.ARM64
open private Discv5.Copy.ARM64.actual from Equal.Discv5CopyARM64

set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

structure Transfer (s t : State) (bs : Bytes) (events : List Observation) : Prop where
  admitted : Entry s
  call : Completed s t events
  steps : events.length ≤ 5 * bs.length + 4
  safe : ∀ ev ∈ events, Granted s ev
  writes : t.mem = s.mem.writeBytes (destination s) bs
  next : destination t = destination s + BitVec.ofNat 64 bs.length
  pc : t.pc = continuation s
  live : t.status = .Running
  stack : t.sp = s.sp
  state : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20
  frame : kept t = kept s

theorem transfer {s : State} {bs : Bytes} (grant : Entry s) (len : size s = bs.length)
    (src : Buffer s.mem (source s) bs) :
    ∃ t events, Transfer s t bs events := by
  obtain ⟨t,events,call,_,_,bound,_⟩ := _root_.ARM64.discv5_copy.equal.termination s grant
  have safe := _root_.ARM64.discv5_copy.equal.memorySafety s t events grant call
  obtain ⟨ret,frame⟩ := _root_.ARM64.discv5_copy.equal.abi s t events grant call
  have write := (Discv5.Copy.ARM64.actual grant call).2.2.1
  have cursor := (_root_.ARM64.discv5_copy.equal.reference s t events grant call).1
  rw [len] at write cursor bound
  rw [show readBytes s.mem (source s) bs.length = bs from src] at write
  refine ⟨t,events,grant,call,bound,safe.1,write,cursor,ret,call.2.2,?_,?_,?_,frame⟩
  · have h := congrArg State.sp frame
    exact h
  · have h := congrArg (fun c : State => c.readReg64 .x19) frame
    exact h
  · have h := congrArg (fun c : State => c.readReg64 .x20) frame
    exact h

theorem Transfer.public {s t u v : State} {a b : Bytes} {xs ys : List Observation}
    (first : Transfer s u a xs) (second : Transfer t v b ys) (eq : PublicEq s t) :
    xs = ys := (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _
      first.admitted second.admitted eq first.call second.call).1

end Discv5.RecordBuild.ARM64
