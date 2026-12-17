import ImportedProofs.Discv5OnNodes.ARM64MatchPost
namespace Discv5.LoadBE.ARM64
open Discv5.Baseline Arm64

structure NodesHost (s : State) (image : Address → Prop) : Prop where
  text : ∀ q, (code s).Contains q → image q
  loaded : ImageLoaded s.pc s.mem
  codeExtent : s.pc.toNat + 32 ≤ 2^64
  readable : Readable s.mem (s.readReg64 .x0) 8
  outside : ¬ (code s).Contains (continuation s)
  executable : s.mem.canExec (continuation s) 4 = true

end Discv5.LoadBE.ARM64

namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

structure LoadArgs (l : Layout) (s : State) : Prop where
  pointer : s.readReg64 .x0 = l.scratch.base+64
  count : s.readReg64 .x1 = 8#64

variable {u : State}

theorem load_entry (o : Start l i d code initial)
    (call : Handoff l code initial u s (childPC initial.pc .load_be) (sitePC initial.pc 29))
    (arg : LoadArgs l s) (host : LoadBE.ARM64.NodesHost s code) :
    LoadBE.ARM64.Entry s 8 := by
  have v := o.before.valid
  have extent : (l.scratch.base+64).toNat + 8 ≤ 2^64 :=
    (SendMessage.offset_within (off := 64) (n := 8) v.scratch.1 (by have := v.room; omega) (by decide)).1
  refine ⟨⟨call.live,by decide,arg.count,host.loaded,host.codeExtent,?_,host.readable,
    call.bounds o |>.2.1,?_⟩,host.outside,host.executable⟩
  · change (s.readReg64 .x0).toNat + 8 ≤ 2^64
    rw [arg.pointer]; exact extent
  · rw [show s.readReg64 (.gpr 30#5) = sitePC initial.pc 29 from call.back]
    exact (o.entry.callerImage 29).1

theorem load_bytes (s : State) (a : Word) (n : Nat) :
    LoadBE.ARM64.inputBytes s.mem a n =
      (Copy.ARM64.readBytes s.mem a n).map UInt8.ofBitVec := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [LoadBE.ARM64.inputBytes,Copy.ARM64.readBytes,List.map_cons,ih]

theorem load_result (data : Supplied l i d s.mem) (full : i.id.length = 8)
    (arg : LoadArgs l s) {ys} (entry : LoadBE.ARM64.Entry s 8)
    (run : LoadBE.ARM64.Completed s t ys) :
    t.readReg64 .x0 = identifier i := by
  have out := ARM64.discv5_load_be.equal.reference s 8 t ys entry run
  have id := data.id full
  unfold readId at id
  have answer := out.1
  change (t.readReg64 .x0).toNat = LoadBE.reference (LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x0) 8) at answer
  rw [arg.pointer,load_bytes,id] at answer
  rw [identifier,← answer,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Discv5.OnNodes.ARM64
